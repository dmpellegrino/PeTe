import RealPolyD
namespace TypicalBH
open Real Finset
noncomputable section
variable {m n : ℕ}
def bitD (b : Bool) : ℝ := if b then 1 else -1
def chiD (x : Fin n → Bool) (a : Fin n → ℕ) := ∏ k, bitD (x k)^a k
def vertexD (m : ℕ) (x : Fin n → Bool) : VecD m n :=
  WithLp.toLp 2 (fun a => chiD x a.val)
def unitD (m : ℕ) (x : Fin n → Bool) := (√((full m n).card:ℝ))⁻¹ • vertexD m x

lemma absChiD (x : Fin n → Bool) (a : Fin n → ℕ) : |chiD x a| = 1 := by
  unfold chiD
  rw [Finset.abs_prod]
  apply prod_eq_one
  intro k _
  cases h : x k <;> simp [abs_pow,bitD]

lemma unitNormD [NeZero n] (m : ℕ) (x : Fin n → Bool) : ‖unitD m x‖ = 1 := by
  have h : ‖vertexD m x‖^2 = ((full m n).card:ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [vertexD,Real.norm_eq_abs,absChiD]
  have hp : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  rw [unitD,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← h, sqrt_sq (norm_nonneg _)]
  exact inv_mul_cancel₀ (by rw [← h] at hp; exact fun hz => by simp [hz] at hp)

lemma vertexEvalD (x : Fin n → Bool) (a : VecD m n) :
    √2 * inner ℝ (unitD m x) a ≤ realSupD (√2 • a) / √((full m n).card:ℝ) := by
  let z : CubeD n := fun k => ⟨bitD (x k),by unfold bitD; split <;> norm_num⟩
  have eq : √2 * inner ℝ (vertexD m x) a = realPolyD (√2 • a) z := by
    simp [PiLp.inner_apply,vertexD,chiD,realPolyD,z,mul_sum,mul_assoc]
  rw [unitD,real_inner_smul_left,mul_left_comm,eq,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (evalBoundD _ _)) (by positivity)

lemma moveChiD (x : Fin n → Bool) (a b : Fin n → ℕ) (i j : Fin n)
    (h : ∀ k, b k + (if k=i then 1 else 0) = a k + (if k=j then 1 else 0)) :
    chiD x b * bitD (x i) = chiD x a * bitD (x j) := by
  have he := prod_congr (s₁ := univ) rfl (fun k _ => congrArg (fun l : ℕ => bitD (x k)^l) (h k))
  simp only [pow_add,prod_mul_distrib] at he
  simpa [chiD] using he
#print axioms unitNormD
#print axioms vertexEvalD
#print axioms moveChiD
end
end TypicalBH
