/- Ordered nested selection and fibre bound in Section 3 (BH exponent). -/
import Qudit_V10_WeightsChoice

open scoped BigOperators
namespace QuditExponentSelection
open Classical
noncomputable section
variable {ν : Type*} [Fintype ν] {d : ℕ}

abbrev Supports (ν : Type*) (d : ℕ) := {s : Finset ν // s.card = d}

def rest (rho : ℕ → Finset ν → ν) (s : Finset ν) : ℕ → Finset ν
  | 0 => s
  | j+1 => (rest rho s j).erase (rho j (rest rho s j))

def picked (rho : ℕ → Finset ν → ν) (s : Finset ν) (j : ℕ) : ν := rho j (rest rho s j)

def ValidChoice (rho : ℕ → Finset ν → ν) (d : ℕ) : Prop :=
  ∀ j R, j < d → R.card = d-j → rho j R ∈ R

theorem rest_subset (rho : ℕ → Finset ν → ν) (s : Finset ν) (j : ℕ) : rest rho s j ⊆ s := by
  induction j with
  | zero => exact Finset.Subset.refl _
  | succ j ih => exact (Finset.erase_subset _ _).trans ih

theorem rest_antitone (rho : ℕ → Finset ν → ν) (s : Finset ν) : Antitone (rest rho s) := by
  apply antitone_nat_of_succ_le
  intro j
  exact Finset.erase_subset _ _

theorem rest_card (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) (j : ℕ) (hj : j ≤ d) : (rest rho s.val j).card = d-j := by
  induction j with
  | zero => exact s.property
  | succ j ih =>
    have hj' : j < d := by omega
    have hi := ih hj'.le
    change ((rest rho s.val j).erase (rho j (rest rho s.val j))).card = _
    rw [Finset.card_erase_of_mem (hrho j _ hj' hi), hi]
    omega

theorem picked_mem_rest (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) (j : Fin d) : picked rho s.val j ∈ rest rho s.val j :=
  hrho j _ j.isLt (rest_card rho hrho s j j.isLt.le)

theorem picked_mem (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) (j : Fin d) : picked rho s.val j ∈ s.val :=
  rest_subset rho s.val j (picked_mem_rest rho hrho s j)

theorem picked_ne_of_lt (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) (j k : Fin d) (hjk : j < k) :
    picked rho s.val j ≠ picked rho s.val k := by
  have hk := picked_mem_rest rho hrho s k
  have hs : rest rho s.val k ⊆ rest rho s.val (j+1) := rest_antitone rho s.val hjk
  intro he
  have h := hs hk
  rw [← he] at h
  change picked rho s.val j ∈ (rest rho s.val j).erase (picked rho s.val j) at h
  exact (Finset.mem_erase.mp h).1 rfl

theorem picked_injective (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) : Function.Injective (fun j : Fin d => picked rho s.val j) := by
  intro j k h
  rcases lt_trichotomy j k with hjk|hjk|hjk
  · exact (picked_ne_of_lt rho hrho s j k hjk h).elim
  · exact hjk
  · exact (picked_ne_of_lt rho hrho s k j hjk h.symm).elim

theorem picked_image (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (s : Supports ν d) :
    Finset.univ.image (fun j : Fin d => picked rho s.val j) = s.val := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact picked_mem rho hrho s j
  · rw [Finset.card_image_of_injective _ (picked_injective rho hrho s)]
    simp [s.property]

/-- Distinct initial supports give different d-tuples. -/
theorem order_injective (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d) :
    Function.Injective (fun s : Supports ν d => fun j : Fin d => picked rho s.val j) := by
  intro s t h
  apply Subtype.ext
  rw [← picked_image rho hrho s, ← picked_image rho hrho t]
  exact congrArg (fun f : Fin d → ν => Finset.univ.image f) h

def cSquare (a : Supports ν d → ℝ) (R : Finset ν) : ℝ :=
    ∑ s : Supports ν d, if R ⊆ s.val then a s^2 else 0

def mixed (rho : ℕ → Finset ν → ν) (a : Supports ν d → ℝ) (j : Fin d) : ℝ :=
    ∑ v : ν, Real.sqrt (∑ s : Supports ν d, if picked rho s.val j = v then a s ^ 2 else 0)

/-- The actual fibre estimate in the article, for every coordinate and value. -/
theorem nested_fibre_bound (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (a : Supports ν d → ℝ) (j : Fin d) (v : ν) :
    (∑ s : Supports ν d, if picked rho s.val j = v then a s^2 else 0) ≤
      ∑ R : Supports ν (d-j), if rho j R.val = v then cSquare a R.val else 0 := by
  calc
    _ ≤ ∑ s : Supports ν d, ∑ R : Supports ν (d-j),
        if rho j R.val = v ∧ R.val ⊆ s.val then a s^2 else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      by_cases hp : picked rho s.val j = v
      · simp only [if_pos hp]
        let R : Supports ν (d-j) := ⟨rest rho s.val j, rest_card rho hrho s j j.isLt.le⟩
        have hterm : (if rho j R.val = v ∧ R.val ⊆ s.val then a s^2 else 0) = a s^2 :=
          if_pos ⟨hp,rest_subset rho s.val j⟩
        calc
          _ = (if rho j R.val = v ∧ R.val ⊆ s.val then a s^2 else 0) := hterm.symm
          _ ≤ _ := Finset.single_le_sum (f := fun R : Supports ν (d-j) =>
            if rho j R.val = v ∧ R.val ⊆ s.val then a s^2 else 0)
            (fun _ _ => by dsimp only; split <;> positivity) (Finset.mem_univ R)
      · simp only [if_neg hp]
        exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R hR
      by_cases he : rho j R.val = v <;> simp [he,cSquare]

theorem nested_mixed_bound (rho : ℕ → Finset ν → ν) (hrho : ValidChoice rho d)
    (a : Supports ν d → ℝ) (j : Fin d) :
    mixed rho a j ≤ ∑ v : ν, Real.sqrt
      (∑ R : Supports ν (d-j), if rho j R.val = v then cSquare a R.val else 0) :=
  Finset.sum_le_sum (fun v hv => Real.sqrt_le_sqrt (nested_fibre_bound rho hrho a j v))

#print axioms rest_card
#print axioms picked_injective
#print axioms order_injective
#print axioms nested_fibre_bound
#print axioms nested_mixed_bound
end
end QuditExponentSelection
