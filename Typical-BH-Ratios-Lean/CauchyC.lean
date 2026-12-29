import ExtractC
import GeometricLimit
import KernelC
namespace TypicalBH
open Torus Moments MeasureTheory Finset Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem kernelMoment (m k : ℕ) (u : T n) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ((1-r)^n*r^m*‖Q (full m n) u‖)^(2*k) ≤
      ∫ z : T 1, ∏ j, (kerC r (u j * z 0))^(2*k) ∂μ 1 := by
  have hlim := geometricLimit m u hr h1
  have hconst := hlim.congr' (show _ =ᶠ[atTop] (fun _ : ℕ => (r:ℂ)^m * Q (full m n) u) from
    (eventually_gt_atTop m).mono (fun l hl => finiteExtraction m l hl u r))
  have he := tendsto_nhds_unique hconst tendsto_const_nhds
  let F := fun z : T 1 => (∏ j, (1-(r:ℂ)*(u j:ℂ)*(z 0:ℂ))⁻¹) * conj ((z 0:ℂ)^m)
  let f := fun z => ((1-r:ℝ):ℂ)^n * F z
  have hf : Continuous f := by
    have hne (j : Fin n) (z : T 1) : 1-(r:ℂ)*(u j:ℂ)*(z 0:ℂ) ≠ 0 := by
      rw [mul_assoc, ← Circle.coe_mul]
      exact kerDen hr h1 _
    unfold f F
    fun_prop (disch := exact hne _)
  have hi : ‖∫ z, f z ∂μ 1‖ = (1-r)^n*r^m*‖Q (full m n) u‖ := by
    unfold f F
    rw [integral_const_mul, he, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
      mul_assoc]
  have h := kernelJensen (ν := μ 1) f k (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((show Continuous (fun z => ‖f z‖^(2*k)) from hf.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi] at h
  refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [f, F, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
    Complex.norm_conj, Circle.norm_coe, one_pow, mul_one, norm_prod, norm_inv,
    kerC, Circle.coe_mul, ← mul_assoc, prod_pow, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, prod_inv_distrib, div_eq_mul_inv]
#print axioms kernelMoment
end
end TypicalBH
