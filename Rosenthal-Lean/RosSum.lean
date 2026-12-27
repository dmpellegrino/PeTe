import RosPadding
open Finset
namespace RosSum

variable {n L : ℕ} {p C w : ℝ}

noncomputable def directMap (w : ℝ) (J : (Fin n → ℝ) →ₗ[ℝ] (Fin L → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin L → ℝ) where
  toFun x := Sum.elim x (fun j => w * J x j)
  map_add' x y := by
    ext i
    cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i
    cases i <;> simp [mul_left_comm]

theorem direct (p : ℝ) (hw : 0 ≤ w) (J : (Fin n → ℝ) →ₗ[ℝ] (Fin L → ℝ)) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+L) → ℝ),
      ∀ x, (∑ i, |T x i|^p) = (∑ i, |x i|^p) + w^p * ∑ j, |J x j|^p := by
  let T := directMap w J
  refine ⟨(RosPadding.relabel finSumFinEquiv.symm).comp T, ?_⟩
  intro x
  refine (finSumFinEquiv.symm.sum_comp (fun i => |T x i|^p)).trans ?_
  rw [Fintype.sum_sum_type, mul_sum]
  simp only [T, directMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
    abs_mul, abs_of_nonneg hw, Real.mul_rpow hw (abs_nonneg _)]

theorem direct_bounds (p : ℝ) (hc : 0 ≤ C) (hw : 0 ≤ w) (J : (Fin n → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (hJ : ∀ v, (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
      (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2)) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+L) → ℝ),
    ∀ x, let U := ∑ i, |x i|^p
         let V := w^p * (∑ i, x i ^ 2)^(p/2)
         max U V ≤ ∑ i, |T x i|^p ∧ (∑ i, |T x i|^p) ≤ (1+C) * max U V := by
  obtain ⟨T, hT⟩ := direct p hw J
  refine ⟨T, ?_⟩
  intro x
  dsimp only
  rw [hT x]
  have hp : 0 ≤ w^p := Real.rpow_nonneg hw _
  have hx : 0 ≤ ∑ i, |x i|^p := sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hj : 0 ≤ ∑ i, |J x i|^p := sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  constructor
  · exact max_le (le_add_of_nonneg_right (mul_nonneg hp hj))
      ((mul_le_mul_of_nonneg_left (hJ x).1 hp).trans (le_add_of_nonneg_left hx))
  · rw [add_mul, one_mul]
    refine add_le_add (le_max_left _ _) ?_
    apply le_trans (mul_le_mul_of_nonneg_left (hJ x).2 hp)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hc
#print axioms direct_bounds
end RosSum
