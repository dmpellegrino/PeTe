import RosNorm
import RosKh
import RosSigns

open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The arbitrary-weight maximum norm in Theorem A of V47. -/
def X {K : Type} [NormedField K] (w : Fin n → ℝ) (x : Fin n → K) : ℝ :=
  max (RosComplex.lp p x) (Real.sqrt (∑ i, (w i * ‖x i‖)^2))


def Fits {K : Type} [NormedField K] (w : Fin n → ℝ) (D : ℝ) (N : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : (Fin n → K) →ₗ[K] (Fin N → K),
    ∀ x, a * X p w x ≤ RosComplex.lp p (T x) ∧
      RosComplex.lp p (T x) ≤ a * D * X p w x

/-- A scalar-weight-free version of the row identity from RosRows. -/
lemma row_identity (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (x : Fin n → ℝ) (j : Fin N) :
    T x j = ∑ i, x i * T (Pi.single i 1) j := by
  have he : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) := by
    ext a
    simp [sum_apply, Pi.single_apply]
  conv => lhs; rw [he]
  simp [map_sum, sum_apply]

/-- The column estimate used in the weighted lower bound. -/
theorem column_bound (hp : 0 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, RosComplex.lp p (T x) ≤ X p w x) (i : Fin n) :
    (∑ j, |T (Pi.single i 1) j|^p.toReal) ≤ 1 := by
  let x : Fin n → ℝ := Pi.single i 1
  have hx : RosComplex.lp p x ^ p.toReal = 1 := by
    rw [RosNorm.lp_pow hp, sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x, Pi.single_eq_of_ne hji, Real.zero_rpow hp.ne']
    · simp
  have hl : RosComplex.lp p x ≤ 1 := by
    by_contra! h
    have h' := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h hp
    rw [hx, Real.one_rpow] at h'
    exact (lt_irrefl _ h')
  have hs : (∑ j, (w j * ‖x j‖)^2) = (w i)^2 := by
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x, Pi.single_eq_of_ne hji]
    · simp
  have hX : X p w x ≤ 1 := by
    unfold X
    rw [hs, Real.sqrt_sq (hw i)]
    exact max_le hl (hw' i)
  have h := Real.rpow_le_rpow (norm_nonneg _) ((hT x).trans hX) hp.le
  change RosComplex.lp p (T x) ^ p.toReal ≤ (1 : ℝ) ^ p.toReal at h
  rw [RosNorm.lp_pow hp, Real.one_rpow] at h
  exact h

/-- The numerical step after testing a weighted row: if its mass exceeds H,
the p-power term controls it. This is independent of the dimensions. -/
lemma row_split {S H A r : ℝ} (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hA : 0 ≤ A) (hr : 0 < r) (h : S ≤ max A (Real.sqrt (H * S))) :
    S ^ r ≤ A ^ r + H ^ r := by
  by_cases hSH : S ≤ H
  · exact (Real.rpow_le_rpow hS hSH hr.le).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hA _))
  · have hlt : H < S := lt_of_not_ge hSH
    have hroot : Real.sqrt (H * S) < S := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith [mul_lt_mul_of_pos_right hlt (show 0 < S by linarith)]
    have hSA : S ≤ A := by
      rcases le_total A (Real.sqrt (H * S)) with hh | hh
      · rw [max_eq_right hh] at h
        exact False.elim (not_lt_of_ge h hroot)
      · simpa [max_eq_left hh] using h
    exact (Real.rpow_le_rpow hS hSA hr.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hH _))

/-- The weighted row estimate before summing over the rows (Section 2).
Here H can be any nonnegative upper bound for w_i^2 z_i. -/
theorem weighted_row (hp : 2 < p.toReal) (w z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) {H : ℝ} (hH : 0 ≤ H)
    (hwz : ∀ i, w i ^ 2 * z i ≤ H)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, RosComplex.lp p (T x) ≤ X p w x) (j : Fin N) :
    let a := fun i => T (Pi.single i 1) j
    let S := ∑ i, a i ^ 2 * z i
    S ^ (p.toReal / 2) ≤
      RosComplex.lp p (fun i => a i * z i) ^ (p.toReal / 2) + H ^ (p.toReal / 2) := by
  dsimp only
  let a : Fin n → ℝ := fun i => T (Pi.single i 1) j
  let y : Fin n → ℝ := fun i => a i * z i
  let S : ℝ := ∑ i, a i ^ 2 * z i
  change S ^ (p.toReal / 2) ≤ RosComplex.lp p y ^ (p.toReal / 2) + H ^ (p.toReal / 2)
  have hs : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hz i)
  have hy : T y j = S := by
    rw [row_identity T y j]
    apply sum_congr rfl
    intro i _
    dsimp [y, a]
    ring
  have h0 : 0 < p.toReal := by linarith
  have hr : S ≤ RosComplex.lp p (T y) := by
    have h : |T y j|^p.toReal ≤ ∑ k, |T y k|^p.toReal :=
      single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg (T y k)) _) (mem_univ j)
    rw [hy, abs_of_nonneg hs, ← RosNorm.lp_pow h0] at h
    exact (Real.rpow_le_rpow_iff hs (norm_nonneg _) h0).mp h
  have hsum : (∑ i, (w i * ‖y i‖)^2) ≤ H * S := by
    unfold S
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp only [y]
    calc
      w i ^ 2 * (a i * z i)^2 = (w i ^ 2 * z i) * (a i ^ 2 * z i) := by ring
      _ ≤ H * (a i ^ 2 * z i) := mul_le_mul_of_nonneg_right (hwz i) (mul_nonneg (sq_nonneg _) (hz i))
  apply row_split hs hH (norm_nonneg _) (by linarith)
  exact (hr.trans (hT y)).trans (max_le_max le_rfl (Real.sqrt_le_sqrt hsum))

#print axioms weighted_row
#print axioms column_bound
#print axioms row_split
end
end RosWeighted
