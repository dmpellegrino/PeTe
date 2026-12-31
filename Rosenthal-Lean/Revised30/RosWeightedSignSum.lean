import RosWeightedTarget

open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The lower estimate applied to all weighted sign vectors. -/
theorem sign_sum (hp : 2 < p.toReal) (w z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) {D B : ℝ} (hD : 0 < D)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, X p w x / D ≤ RosComplex.lp p (T x))
    (kh : ∀ (a : Fin n → ℝ), (∑ ε : Fin n → Bool, |∑ i, (if ε i then a i * Real.sqrt (z i)
        else -(a i * Real.sqrt (z i)))|^p.toReal) ≤
        (Fintype.card (Fin n → Bool):ℝ)*B*(∑ i, a i^2*z i)^(p.toReal/2)) :
    (∑ i, w i^2*z i)^(p.toReal/2) / D^p.toReal ≤
      B * ∑ j, (∑ i, T (Pi.single i 1) j ^ 2 * z i)^(p.toReal/2) := by
  let x (ε : Fin n → Bool) : Fin n → ℝ := fun i =>
    if ε i then Real.sqrt (z i) else -Real.sqrt (z i)
  let V := ∑ i, w i^2*z i
  have hV : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hz i)
  have hp0 : 0 < p.toReal := by linarith
  have hpow (ε : Fin n → Bool) :
      (∑ i, (w i * ‖x ε i‖)^2) = V := by
    apply sum_congr rfl
    intro i _
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    dsimp [x]
    split <;> simp [Real.sq_sqrt (hz i)]
  have hl (ε : Fin n → Bool) : V^(p.toReal/2) / D^p.toReal ≤
      ∑ j, |T (x ε) j|^p.toReal := by
    have h : Real.sqrt V / D ≤ RosComplex.lp p (T (x ε)) := by
      apply le_trans _ (hT (x ε))
      apply div_le_div_of_nonneg_right _ hD.le
      unfold X
      rw [hpow ε]
      exact le_max_right _ _
    have he := Real.rpow_le_rpow (div_nonneg (Real.sqrt_nonneg _) hD.le) h hp0.le
    change (Real.sqrt V / D)^p.toReal ≤ RosComplex.lp p (T (x ε))^p.toReal at he
    rw [Real.div_rpow (Real.sqrt_nonneg _) hD.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hV, RosNorm.lp_pow hp0] at he
    rw [show (1/2:ℝ)*p.toReal = p.toReal/2 by ring] at he
    exact he
  have hx (ε : Fin n → Bool) (j : Fin N) :
      T (x ε) j = ∑ i, if ε i then T (Pi.single i 1) j * Real.sqrt (z i)
        else -(T (Pi.single i 1) j * Real.sqrt (z i)) := by
    rw [row_identity T (x ε) j]
    apply sum_congr rfl
    intro i _
    dsimp [x]
    split <;> ring
  have hc : (0:ℝ) < Fintype.card (Fin n → Bool) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  have hh := Finset.sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun ε _ => hl ε
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hh
  refine hh.trans ?_
  rw [← mul_assoc, mul_sum]
  apply sum_le_sum
  intro j _
  simp_rw [hx]
  exact kh (fun i => T (Pi.single i 1) j)

#print axioms sign_sum
end
end RosWeighted
