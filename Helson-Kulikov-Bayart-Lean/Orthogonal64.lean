import Endpoint63
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real
open scoped ComplexConjugate
variable {n : ℕ} {p : ℝ}

theorem circle_cross64 (p : ℝ) {a b : ℕ} (h : a ≠ b) :
    (∫ z, z^a * conj (z^b) ∂bergman p) = 0 := by
  let t := π / ((a:ℝ) - b)
  have hn : (a:ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have he : Complex.exp (t*Complex.I)^a * conj (Complex.exp (t*Complex.I)^b) = -1 := by
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj,map_mul,
      Complex.conj_natCast,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
    have ht : ((a:ℂ)-b)*t = π := by
      unfold t
      exact_mod_cast (mul_div_cancel₀ π hn)
    convert Complex.exp_pi_mul_I using 2
    rw [← ht]
    ring
  let F := fun z : ℂ => z^a * conj (z^b)
  have hc : Continuous F := (continuous_id.pow a).mul (Complex.continuous_conj.comp (continuous_id.pow b))
  have ht := turn_bergman p t
  have hi := integral_map ht.measurable.aemeasurable
    (hc.aestronglyMeasurable (μ := Measure.map (turn t) (bergman p)))
  rw [ht.map_eq] at hi
  have H : ∀ z, F (turn t z) = -F z := by
    intro z
    unfold F turn
    rw [mul_pow,mul_pow,map_mul,mul_mul_mul_comm,he,neg_one_mul]
  simp_rw [H,integral_neg] at hi
  change (∫ z, F z ∂bergman p) = 0
  linear_combination hi / 2

def mono64 (a : Fin n →₀ ℕ) (y : Fin n → ℂ) := ∏ j, y j ^ a j

theorem cross64 (hp : 1 < p) (a b : Fin n →₀ ℕ) :
    (∫ y, mono64 a y * conj (mono64 b y) ∂bergmanLaw n p) =
      ∏ j, ∫ z, z^(a j) * conj (z^(b j)) ∂bergman p := by
  letI : MeasureSpace ℂ := ⟨bergman p⟩
  letI : IsProbabilityMeasure (volume : Measure ℂ) := bergman_probability hp
  simp only [mono64,map_prod,← Finset.prod_mul_distrib]
  exact integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => ℂ)
    (fun j z => z^(a j) * conj (z^(b j)))

theorem orthogonal64 (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ) :
    (∫ y, ‖eval y P‖^2 ∂bergmanLaw n p) =
      ∑ a ∈ P.support, ‖coeff a P‖^2 * ∏ j, (∫ z, (‖z‖^2)^(a j) ∂bergman p) := by
  let T := fun (a b : Fin n →₀ ℕ) y =>
    (coeff a P * conj (coeff b P)) * (mono64 a y * conj (mono64 b y))
  have hi (a b) : Integrable (T a b) (bergmanLaw n p) := by
    apply joint_cont_integrable hp
    unfold T mono64
    apply continuous_const.mul
    apply Continuous.mul (by fun_prop)
    exact Complex.continuous_conj.comp (show Continuous (mono64 b) by unfold mono64; fun_prop)
  have he (y : Fin n → ℂ) : eval y P = ∑ a ∈ P.support, coeff a P * mono64 a y := by
    rw [eval_eq]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (coeff a P * ·) (Finsupp.prod_fintype a (fun j k => y j ^ k) (by simp))
  have hs (y : Fin n → ℂ) : ((‖eval y P‖^2 : ℝ) : ℂ) =
      ∑ a ∈ P.support, ∑ b ∈ P.support, T a b y := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,he,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold T
    rw [map_mul,mul_mul_mul_comm]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [hs]
  rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => hi a b))]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finset_sum _ (fun b _ => hi a b),Finset.sum_eq_single_of_mem a ha]
  · unfold T
    rw [integral_const_mul,cross64 hp,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul,Complex.ofReal_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with z
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,pow_right_comm]
  · intro b _ h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (a : Fin n → ℕ) ≠ b from
      fun he => h (Finsupp.ext (congrFun he.symm)))
    unfold T
    rw [integral_const_mul,cross64 hp,Finset.prod_eq_zero (Finset.mem_univ j)
      (circle_cross64 p hj),mul_zero]

#print axioms orthogonal64
end Helson
