import GridF
import NetTailC
namespace TypicalBH
open MeasureTheory Radial Torus Real

theorem pointF {m n : ℕ} [NeZero n] (z : T (m*n)) {s : ℝ} (hs : 0 ≤ s) :
    (gaussian (Coeff (supportF m n))).real
      {a | s*√((supportF m n).card:ℝ) < ‖poly (supportF m n) (coeffs a) z‖} =
      exp (-(s^2)) := by
  let Λ := supportF m n
  let N := (Λ.card : ℝ)
  have hn : 0 < N := by unfold N Λ; rw [cardF]; exact_mod_cast pow_pos (NeZero.pos n) m
  let b : ↥Λ → ℂ := fun i => (∏ j, (z j : ℂ)^i.val j) / (↑(√N) : ℂ)
  have hb : ∑ i, ‖b i‖^2 = 1 := by
    have he (i) : ‖b i‖^2 = 1/N := by
      simp [b, norm_prod, Circle.norm_coe, sq_sqrt hn.le]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_one_div_cancel hn.ne'
  have hl := unitLawC Λ b hb
  have hm : Measurable (fun a : Coeff Λ => ∑ i, a i * b i) := by fun_prop
  have hp := planarTailC hs
  rw [measureReal_def, ← hl, Measure.map_apply hm (measurableSet_lt measurable_const measurable_norm)] at hp
  refine Eq.trans ?_ hp
  unfold Measure.real
  congr 2
  ext a
  change s * √N < ‖poly Λ (coeffs a) z‖ ↔ s < ‖∑ i, a i * b i‖
  have hsum : ∑ i, a i * b i = poly Λ (coeffs a) z / (↑(√N):ℂ) := by
    simp only [poly, coeffs, b, ← mul_div_assoc, Finset.sum_div]
    rfl
  rw [hsum, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    lt_div_iff₀ (sqrt_pos.mpr hn)]
#print axioms pointF
end TypicalBH
