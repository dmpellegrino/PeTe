import RosWeightedGeometricNetBudget
open Finset
namespace RosWeighted
noncomputable section
variable {J : ℕ} {l : Fin J → ℕ} {K : Type} [NormedField K] [NormedSpace ℝ K]

theorem listWeight_pos (hl : ∀ j, 0 < l j) (d : listIndex l) : 0 < listWeight l d :=
  inv_pos.mpr (by exact_mod_cast hl d.1)

theorem listMoment_nonneg (p : ℝ) (g : (j : Fin J) → Fin (l j) → K) : 0 ≤ listMoment p g :=
  sum_nonneg fun j _ => div_nonneg (sum_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)

theorem momentRoot_le_one_iff (t p : ℝ) (ht : 0 ≤ t) (hp : 0 < p) :
    t^(1/p) ≤ 1 ↔ t ≤ 1 := by
  constructor
  · intro h
    have he := Real.rpow_le_rpow (Real.rpow_nonneg ht _) h hp.le
    rw [one_div,Real.rpow_inv_rpow ht hp.ne',Real.one_rpow] at he
    exact he
  · intro h
    simpa using Real.rpow_le_rpow ht h (by positivity : 0 ≤ 1/p)

theorem listGauge_le_one_iff (p : ℝ) (hp : 0 < p) (g : (j : Fin J) → Fin (l j) → K) :
    listGauge p g ≤ 1 ↔ listMoment p g ≤ 1 ∧ listMoment 2 g ≤ 1 := by
  unfold listGauge
  rw [max_le_iff,momentRoot_le_one_iff _ _ (listMoment_nonneg _ _) hp,
    momentRoot_le_one_iff _ _ (listMoment_nonneg _ _) (by norm_num)]

theorem listGauge_nonneg (p : ℝ) (hl : ∀ j, 0 < l j) (g : (j : Fin J) → Fin (l j) → K) :
    0 ≤ listGauge p g := by
  rw [listGauge_eq_mixed]
  exact mixedGauge_nonneg _ _ (fun d => (listWeight_pos hl d).le) _

theorem listGauge_eq_zero (p : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j)
    (g : (j : Fin J) → Fin (l j) → K) : listGauge p g = 0 ↔ g = 0 := by
  rw [listGauge_eq_mixed,mixedGauge_eq_zero p hp _ (listWeight_pos hl)]
  constructor
  · intro h
    apply (listFlatten l).injective
    exact h
  · rintro rfl
    rfl

theorem listGauge_smul (p : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j)
    (a : ℝ) (g : (j : Fin J) → Fin (l j) → K) :
    listGauge p (a • g) = ‖a‖*listGauge p g := by
  simp only [listGauge_eq_mixed]
  have h : listFlatten l (a • g) = a • listFlatten l g := rfl
  rw [h,mixedGauge_smul p hp _ (fun d => (listWeight_pos hl d).le)]

theorem listGauge_homogeneous_bound (p A : ℝ) (hp : 1 ≤ p) (hl : ∀ j, 0 < l j)
    (F : ((j : Fin J) → Fin (l j) → K) → ℝ)
    (hF : ∀ a x, F (a • x) = ‖(a:ℝ)‖*F x)
    (hb : ∀ g, listGauge p g ≤ 1 → F g ≤ A) :
    ∀ g, F g ≤ A*listGauge p g := by
  intro g
  by_cases hg : listGauge p g = 0
  · have h0 := (listGauge_eq_zero p hp hl g).mp hg
    rw [hg,mul_zero,h0]
    simpa using le_of_eq (hF 0 0)
  · have hpos : 0 < listGauge p g := lt_of_le_of_ne (listGauge_nonneg p hl g) (Ne.symm hg)
    let a := (listGauge p g)⁻¹
    have ha : 0 < a := inv_pos.mpr hpos
    have hunit : listGauge p (a • g) ≤ 1 := by
      rw [listGauge_smul p hp hl,Real.norm_of_nonneg ha.le]
      exact le_of_eq (inv_mul_cancel₀ hg)
    have h := hb _ hunit
    rw [hF,Real.norm_of_nonneg ha.le] at h
    change (listGauge p g)⁻¹*F g ≤ A at h
    exact (div_le_iff₀ hpos).mp (by simpa [div_eq_mul_inv,mul_comm] using h)

#print axioms listGauge_le_one_iff
#print axioms listGauge_homogeneous_bound
end
end RosWeighted
