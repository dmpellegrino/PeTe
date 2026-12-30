import Haar64
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real
open scoped ComplexConjugate
open AddCircle
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p : ℝ}

theorem phase_cross64 {a b : ℕ} (h : a ≠ b) :
    (∫ z, (unit64 z)^a * conj ((unit64 z)^b) ∂haarAddCircle) = 0 := by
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
  let F := fun z => unit64 z ^ a * conj (unit64 z ^ b)
  have h (z) : F (z+anglePoint t) = -F z := by
    have e : unit64 (z+anglePoint t) = Complex.exp (t*Complex.I) * unit64 z := by
      have h1 : unit64 (anglePoint t) = Complex.exp (t*Complex.I) := by
        simpa [unit64] using angle_char 1 t
      rw [← h1,mul_comm]
      simp only [unit64,fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
    unfold F
    rw [e,mul_pow,mul_pow,map_mul,mul_mul_mul_comm,he,neg_one_mul]
  have hi := integral_add_right_eq_self (μ := haarAddCircle) F (anglePoint t)
  simp_rw [h,integral_neg] at hi
  change (∫ z, F z ∂haarAddCircle) = 0
  linear_combination -hi / 2

def phaseMono64 (a : Fin n →₀ ℕ) (y : Fin n → UnitAddCircle) := ∏ j, unit64 (y j) ^ a j

theorem phase_prod64 (a b : Fin n →₀ ℕ) :
    (∫ y, phaseMono64 a y * conj (phaseMono64 b y) ∂Measure.pi (fun _ => haarAddCircle)) =
      ∏ j, (∫ z, unit64 z ^ (a j) * conj (unit64 z ^ (b j)) ∂haarAddCircle) := by
  simp only [phaseMono64,map_prod,← Finset.prod_mul_distrib]
  exact integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => UnitAddCircle)
    (fun j z => unit64 z ^ (a j) * conj (unit64 z ^ (b j)))

theorem parseval64 (P : MvPolynomial (Fin n) ℂ) :
    haarMass64 2 P = ∑ a ∈ P.support, ‖coeff a P‖^2 := by
  unfold haarMass64
  simp only [rpow_two]
  have c (a : Fin n →₀ ℕ) : Continuous (phaseMono64 a) := by
    unfold phaseMono64 unit64
    fun_prop
  let T := fun (a b : Fin n →₀ ℕ) y =>
    (coeff a P * conj (coeff b P)) * (phaseMono64 a y * conj (phaseMono64 b y))
  have hi (a b) : Integrable (T a b) (Measure.pi (fun _ => haarAddCircle)) :=
    (continuous_const.mul ((c a).mul (Complex.continuous_conj.comp (c b)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (y : Fin n → UnitAddCircle) : eval (fun j => unit64 (y j)) P = ∑ a ∈ P.support, coeff a P * phaseMono64 a y := by
    rw [eval_eq]
    apply Finset.sum_congr rfl
    intro a _
    exact congrArg (coeff a P * ·) (Finsupp.prod_fintype a (fun j k => unit64 (y j) ^ k) (by simp))
  have hs (y : Fin n → UnitAddCircle) : ((‖eval (fun j => unit64 (y j)) P‖^2 : ℝ) : ℂ) =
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
    rw [integral_const_mul,phase_prod64,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,norm_unit64,one_pow]
    simp
  · intro b _ h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show (a : Fin n → ℕ) ≠ b from
      fun he => h (Finsupp.ext (congrFun he.symm)))
    unfold T
    rw [integral_const_mul,phase_prod64,Finset.prod_eq_zero (Finset.mem_univ j)
      (phase_cross64 hj),mul_zero]

#print axioms parseval64
theorem endpoint_two64 (P : MvPolynomial (Fin n) ℂ) :
    (∑ j ∈ P.support, coeffMass64 (2/2-1) P j) = haarMass64 2 P := by
  rw [parseval64]
  norm_num [coeffMass64,d,b]

#print axioms endpoint_two64
end Helson
