import TwoEnergies
noncomputable section
namespace Helson
open MeasureTheory Real
open scoped ComplexConjugate
variable {p κ : ℝ} {w : ℂ}

def rawKernel (p κ : ℝ) (w z : ℂ) :=
  mazur κ ((((1-‖w‖^2 : ℝ) : ℂ) / (1+conj (-w)*z)^2) ^ ((p/κ : ℝ) : ℂ))

theorem raw_kernel_sq (p : ℝ) (hk : 1 < κ) (hw : ‖w‖ < 1) (z : ℂ) :
    ‖rawKernel p κ w z‖^2 = jac (-w) z ^ p := by
  have h : 0 ≤ 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  rw [rawKernel,mazur_norm_sq hk,Complex.norm_cpow_real,← Real.rpow_mul (norm_nonneg _),
    div_mul_cancel₀ _ (show κ ≠ 0 by linarith),norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg h,jac,norm_neg]

theorem raw_kernel_mem (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) :
    MemLp (rawKernel p κ w) 2 (bergman p) := by
  have hm : Measurable (rawKernel p κ w) := by
    unfold rawKernel mazur mazurFactor
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [raw_kernel_sq p hk hw]
  exact disk_cont_integrable hp (jac_continuous hp hw)

def concreteKernel (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) : OneDisk p :=
  (raw_kernel_mem hp hk hw).toLp _

theorem concrete_kernel_ae (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) :
    ⇑(concreteKernel hp hk hw) =ᵐ[bergman p] rawKernel p κ w :=
  (raw_kernel_mem hp hk hw).coeFn_toLp

theorem concrete_kernel_density (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) :
    ∀ᵐ z ∂bergman p, ‖concreteKernel hp hk hw z‖^2 = jac (-w) z ^ p := by
  filter_upwards [concrete_kernel_ae hp hk hw] with z hz
  rw [hz,raw_kernel_sq p hk hw]

theorem concrete_kernel_norm (hp : 1 < p) (hk : 1 < κ) (hw : ‖w‖ < 1) :
    ‖concreteKernel hp hk hw‖ = 1 := by
  letI := bergman_probability hp
  have h := phi_bergman hp (show ‖-w‖ < 1 by rwa [norm_neg]) (fun _ => (1:ℝ))
  simp only [smul_eq_mul,mul_one,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  have hs : ‖concreteKernel hp hk hw‖^2 = 1 := by
    rw [lp_sq_integral,integral_congr_ae (concrete_kernel_density hp hk hw)]
    exact h.symm
  nlinarith [norm_nonneg (concreteKernel hp hk hw)]

#print axioms concrete_kernel_norm
end Helson
