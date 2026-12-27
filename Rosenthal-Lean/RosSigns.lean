import RosNorm

open scoped ENNReal
open RosComplex Finset

namespace RosSigns
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {n N : ℕ} {w B : ℝ}
def sign (ε : Fin n → Bool) (i : Fin n) : ℝ := if ε i then 1 else -1

lemma sign_sq (ε : Fin n → Bool) :
    ∑ i, sign ε i ^ 2 = (n:ℝ) := by
  have h (i : Fin n) : sign ε i ^ 2 = 1 := by unfold sign; split <;> norm_num
  simp [h]

lemma sign_apply (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (ε : Fin n → Bool) (j : Fin N) :
    T (sign ε) j = ∑ i, (if ε i then T (Pi.single i 1) j else -T (Pi.single i 1) j) := by
  have h : sign ε = ∑ i, sign ε i • (Pi.single i 1 : Fin n → ℝ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · simp
  rw [h, map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  unfold sign
  split <;> simp

theorem signs (hp : 2 < p.toReal) (hw : 0 ≤ w)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, ros p w x ≤ lp p (T x))
    (kh : ∀ x : Fin n → ℝ, (∑ ε : Fin n → Bool, |∑ i, (if ε i then x i else -x i)|^p.toReal)
      ≤ (Fintype.card (Fin n → Bool):ℝ)*B*(∑ i,x i^2)^(p.toReal/2)) :
    w ^ p.toReal * (n:ℝ)^(p.toReal/2) ≤ B * ∑ j, (∑ i, T (Pi.single i 1) j ^ 2)^(p.toReal/2) := by
  have hp0 : 0 < p.toReal := by linarith
  have low (ε : Fin n → Bool) : w ^ p.toReal * (n:ℝ)^(p.toReal/2) ≤
      ∑ j, |T (sign ε) j| ^ p.toReal := by
    have r : 0 ≤ ros p w (sign ε) := le_max_of_le_left (norm_nonneg _)
    have h := Real.rpow_le_rpow r (hT (sign ε)) hp0.le
    rw [RosNorm.ros_pow hp0 hw, sign_sq, RosNorm.lp_pow hp0] at h
    exact (le_max_right _ _).trans h
  have hc : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  have h := Finset.sum_le_sum (s := Finset.univ) fun ε _ => low ε
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at h
  refine h.trans ?_
  rw [← mul_assoc, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  simp_rw [sign_apply]
  exact kh (fun i => T (Pi.single i 1) j)

#print axioms signs
end RosSigns
