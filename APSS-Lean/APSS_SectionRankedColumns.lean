import APSS_RankedWeakColumns
import APSS_SectionSquareFunctions

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- For a finite nonnegative vector, the decreasing-rank bound is precisely
the bound on at least one element of every nonempty subset. -/
theorem sectionRank_finite_iff {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    {C : ℝ} (hC : 0 ≤ C) :
    weakRankValue b ≤ C ↔
      ∀ J : Finset (Fin n), J.Nonempty →
        ∃ j ∈ J, b j*Real.sqrt (Real.log ((J.card:ℝ)+1)) ≤ C := by
  classical
  constructor
  · intro h J hJ
    let r := J.card-1
    have hc : 0 < J.card := Finset.card_pos.mpr hJ
    have hcard : J.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ J)
    have hr : r < n := by dsimp [r]; omega
    have hex : ∃ j ∈ J, r ≤ ((gridSort b).symm j).val := by
      by_contra! H
      let f : J → Fin r := fun j => ⟨((gridSort b).symm j.val).val,H j.val j.property⟩
      have hf : Function.Injective f := by
        intro i j h
        apply Subtype.ext
        exact (gridSort b).symm.injective (Fin.ext (congrArg (fun k : Fin r => k.val) h))
      have Hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_coe, Fintype.card_fin] at Hcard
      dsimp [r] at Hcard
      omega
    obtain ⟨j,hj,hjr⟩ := hex
    refine ⟨j,hj,?_⟩
    have H := gridMagnitude_antitone b hjr
    rw [gridMagnitude_at_rank,abs_of_nonneg (hb j)] at H
    have H' := (weakRankValue_test b ⟨r,hr⟩).trans h
    have He : (r:ℝ)+2 = (J.card:ℝ)+1 := by
      have E : r+1=J.card := by dsimp [r]; omega
      exact_mod_cast (show r+2=J.card+1 by omega)
    change gridMagnitude b r * Real.sqrt (Real.log ((r:ℝ)+2)) ≤ C at H'
    rw [He] at H'
    exact (mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)).trans H'
  · intro h
    unfold weakRankValue
    by_cases hn : n=0
    · subst n
      simp [hC]
    haveI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    let e : Fin (k.val+1) ↪ Fin n := ⟨fun i => gridSort b ⟨i.val,lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩,by
      intro i j h
      apply Fin.ext
      exact congrArg (fun k : Fin n => k.val) ((gridSort b).injective h)⟩
    let J := Finset.univ.map e
    have hcard : J.card=k.val+1 := by simp [J]
    have hJ : J.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨j,hj,Hj⟩ := h J hJ
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
    have H : gridMagnitude b k.val ≤ b (e i) := by
      have Hle : i.val ≤ k.val := by omega
      have HH := gridMagnitude_antitone b Hle
      have E : gridMagnitude b i.val = b (e i) := by
        rw [gridMagnitude,dif_pos (lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt))]
        exact abs_of_nonneg (hb _)
      rwa [E] at HH
    have He : (J.card:ℝ)+1=(k.val:ℝ)+2 := by rw [hcard]; push_cast; ring
    rw [He] at Hj
    exact (mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)).trans Hj

/-- Partial column ℓ_s norms, on a fixed column of the infinite matrix. -/
def sectionColumnNorm (A : ℕ → ℕ → ℝ) (s : ℝ) (N j : ℕ) : ℝ :=
  (∑ i : Fin N, |A i j|^s)^(1/s)

theorem sectionColumnNorm_nonneg (A : ℕ → ℕ → ℝ) (s : ℝ) (N j : ℕ) :
    0 ≤ sectionColumnNorm A s N j :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

theorem sectionColumnNorm_mono (A : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Monotone (fun N => sectionColumnNorm A s N j) := by
  intro N K hNK
  change (∑ i : Fin N, |A i j|^s)^(1/s) ≤ (∑ i : Fin K, |A i j|^s)^(1/s)
  rw [Fin.sum_univ_eq_sum_range (fun i => |A i j|^s) N,Fin.sum_univ_eq_sum_range (fun i => |A i j|^s) K]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNK) (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- Infinite column norms in extended nonnegative reals: the supremum of all
partial column norms. This convention includes non-summable columns. -/
def infiniteColumnNorm (A : ℕ → ℕ → ℝ) (s : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (sectionColumnNorm A s N j)

/-- The extended infinite weak ranked-column bound, written with the finite
subset formula so that no prior null-sequence assumption is needed. -/
def infiniteRankedColumnCriterion (A : ℕ → ℕ → ℝ) (s C : ℝ) : Prop :=
  ∀ J : Finset ℕ, J.Nonempty →
    ∃ j ∈ J, infiniteColumnNorm A s j * ENNReal.ofReal (Real.sqrt (Real.log ((J.card:ℝ)+1))) ≤ ENNReal.ofReal C

/-- The finite subset criterion on full columns is exactly the uniform
weak-rank bound on square finite sections. -/
theorem sectionRank_infinite_iff (A : ℕ → ℕ → ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) :
    (∀ N : ℕ, weakRankValue (fun j : Fin N => sectionColumnNorm A s N j) ≤ C) ↔
      infiniteRankedColumnCriterion A s C := by
  classical
  constructor
  · intro h J hJ
    let w := ENNReal.ofReal (Real.sqrt (Real.log ((J.card:ℝ)+1)))
    let f := fun (N : ℕ) (j : ℕ) => ENNReal.ofReal (sectionColumnNorm A s N j)*w
    have hmono (j : ℕ) : Monotone (fun N => f N j) := fun N K hNK =>
      mul_le_mul_right' (ENNReal.ofReal_le_ofReal (sectionColumnNorm_mono A hs j hNK)) _
    by_contra! H
    have hsJ (j : J) : ∃ N : ℕ, ENNReal.ofReal C < f N j.val := by
      have HH := H j.val j.property
      change ENNReal.ofReal C < (⨆ N : ℕ, ENNReal.ofReal (sectionColumnNorm A s N j.val))*w at HH
      rw [ENNReal.iSup_mul] at HH
      exact lt_iSup_iff.mp HH
    choose N hN using hsJ
    let K : ℕ := 1+(∑ j : J, N j)+(∑ j ∈ J, j)
    have hK₁ (j : J) : N j ≤ K := by
      have Hn : N j ≤ ∑ j, N j := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      change N j ≤ 1+(∑ j : J, N j)+(∑ j ∈ J, j)
      omega
    have hK₂ (j : J) : j.val < K := by
      have Hn : j.val ≤ ∑ j ∈ J, j := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) j.property
      change j.val < 1+(∑ j : J, N j)+(∑ j ∈ J, j)
      omega
    let e : J ↪ Fin K := ⟨fun j => ⟨j.val,hK₂ j⟩,by
      intro i j h; exact Subtype.ext (congrArg Fin.val h)⟩
    let J' := Finset.univ.map e
    have hecard : J'.card = J.card := by simp [J']
    have hJ' : J'.Nonempty := Finset.card_pos.mp (by rw [hecard]; exact Finset.card_pos.mpr hJ)
    obtain ⟨j,hj,hB⟩ := (sectionRank_finite_iff (fun j : Fin K => sectionColumnNorm A s K j)
      (fun j => sectionColumnNorm_nonneg A s K j) hC).mp (h K) J' hJ'
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    have H' := (hN j).trans_le (hmono j.val (hK₁ j))
    apply not_lt_of_ge _ H'
    rw [hecard] at hB
    change ENNReal.ofReal (sectionColumnNorm A s K j.val)*w ≤ ENNReal.ofReal C
    rw [← ENNReal.ofReal_mul (sectionColumnNorm_nonneg A s K j.val)]
    exact ENNReal.ofReal_le_ofReal hB
  · intro h N
    apply (sectionRank_finite_iff _ (fun j => sectionColumnNorm_nonneg A s N j) hC).mpr
    intro J hJ
    let e : Fin N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    let J' := J.map e
    have hecard : J'.card=J.card := Finset.card_map _
    have hJ' : J'.Nonempty := Finset.card_pos.mp (by rw [hecard]; exact Finset.card_pos.mpr hJ)
    obtain ⟨j,hj,hB⟩ := h J' hJ'
    obtain ⟨j₀,hj₀,hje⟩ := Finset.mem_map.mp hj
    subst j
    refine ⟨j₀,hj₀,?_⟩
    rw [hecard] at hB
    have H := (mul_le_mul_right' (le_iSup (fun K => ENNReal.ofReal (sectionColumnNorm A s K j₀.val)) N)
      (ENNReal.ofReal (Real.sqrt (Real.log ((J.card:ℝ)+1))))).trans hB
    rw [← ENNReal.ofReal_mul (sectionColumnNorm_nonneg A s N j₀.val)] at H
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp H

#print axioms sectionRank_finite_iff
#print axioms sectionColumnNorm_nonneg
#print axioms sectionColumnNorm_mono
#print axioms sectionRank_infinite_iff
end
end APSS
