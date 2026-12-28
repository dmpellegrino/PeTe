import APSS_GridTopCoordinates
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- With the color of i fixed, other elements of S must avoid that color;
coordinates outside S are unrestricted. -/
def isolatedColorChoices {m b : ℕ} (S : Finset (Fin m)) (i : Fin m) (h : Fin b)
    (j : Fin m) : Finset (Fin b) :=
  if j = i then {h} else if j ∈ S then Finset.univ.erase h else Finset.univ

theorem isolatedColorChoices_mem {m b : ℕ} (S : Finset (Fin m)) (i : Fin m) (h : Fin b)
    (π : Fin m → Fin b) :
    π ∈ Fintype.piFinset (isolatedColorChoices S i h) ↔ π i = h ∧ gridIsolated π S i := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro H
    have hi : π i = h := by simpa [isolatedColorChoices] using H i
    refine ⟨hi,?_⟩
    intro j hj
    have hj' := Finset.mem_erase.mp hj
    have H' := H j
    rw [isolatedColorChoices,if_neg hj'.1,if_pos hj'.2] at H'
    simpa [hi] using (Finset.mem_erase.mp H').1
  · rintro ⟨hi,H⟩ j
    by_cases hji : j = i
    · subst j
      simp [isolatedColorChoices,hi]
    · by_cases hj : j ∈ S
      · have hh := H j (Finset.mem_erase.mpr ⟨hji,hj⟩)
        simp [isolatedColorChoices,hji,hj,← hi,hh]
      · simp [isolatedColorChoices,hji,hj]

/-- Exact number for a fixed color. -/
theorem isolatedColorChoices_card {m b : ℕ} (S : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ S) (h : Fin b) :
    (Fintype.piFinset (isolatedColorChoices S i h)).card =
      (b-1)^(S.card-1)*b^(m-S.card) := by
  rw [Fintype.card_piFinset]
  let f := fun j => (isolatedColorChoices S i h j).card
  change (∏ j, f j) = _
  have hfil : (Finset.univ : Finset (Fin m)).filter (fun j => j ∈ S) = S := by ext j; simp
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
    (fun j => j ∈ S) f
  rw [hfil] at hsplit
  rw [← hsplit]
  have hfirst : ∏ j ∈ S, f j = (b-1)^(S.card-1) := by
    rw [← Finset.insert_erase hi,Finset.prod_insert (Finset.notMem_erase i S)]
    have hfi : f i = 1 := by simp [f,isolatedColorChoices]
    rw [hfi,one_mul]
    have hh : (∏ j ∈ S.erase i, f j) = ∏ _j ∈ S.erase i, (b-1) := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
      simp [f,isolatedColorChoices,hji,hj',Finset.card_erase_of_mem (Finset.mem_univ h)]
    rw [hh,Finset.prod_const,Finset.card_erase_of_mem hi]
    simp [Finset.card_erase_of_mem hi]
  have hsecond : (∏ j ∈ Finset.univ.filter (fun j => j ∉ S), f j) = b^(m-S.card) := by
    have hh : (∏ j ∈ Finset.univ.filter (fun j => j ∉ S), f j) =
        ∏ _j ∈ Finset.univ.filter (fun j => j ∉ S), b := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := by intro he; subst j; exact hj' hi
      simp [f,isolatedColorChoices,hji,hj']
    rw [hh,Finset.prod_const]
    congr 1
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m))) (fun j => j ∈ S)
    rw [hfil,Finset.card_univ,Fintype.card_fin] at hc
    omega
  rw [hfirst,hsecond]

/-- Exact number of all assignments in which a chosen coordinate is
isolated within S. -/
theorem gridIsolated_card {m b : ℕ} (S : Finset (Fin m)) (i : Fin m)
    (hi : i ∈ S) :
    ((Finset.univ : Finset (Fin m → Fin b)).filter (fun π => gridIsolated π S i)).card =
      b*((b-1)^(S.card-1)*b^(m-S.card)) := by
  classical
  let T := (Finset.univ : Finset (Fin m → Fin b)).filter (fun π => gridIsolated π S i)
  have H := Finset.card_eq_sum_card_fiberwise (s := T) (t := Finset.univ)
    (f := fun π => π i) (fun _ _ => Finset.mem_univ _)
  change T.card = _
  rw [H]
  have hf (h : Fin b) : T.filter (fun π => π i = h) =
      Fintype.piFinset (isolatedColorChoices S i h) := by
    ext π
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,isolatedColorChoices_mem]
    exact and_comm
  simp_rw [hf,isolatedColorChoices_card S i hi]
  simp

#print axioms isolatedColorChoices_mem
#print axioms isolatedColorChoices_card
#print axioms gridIsolated_card
end
end APSS
