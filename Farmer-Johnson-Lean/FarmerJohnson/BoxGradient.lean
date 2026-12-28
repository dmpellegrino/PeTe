import FarmerJohnson.BoxDualNorm
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual differential of a scalar ℓq contraction satisfies the
sharp pointwise gradient bound, with no differentiability hypothesis
needed for fderiv (where the derivative is undefined it is zero). -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.BoxGradient
open LatticeVector BoxDualNorm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ℝ≥0∞) [Fact (1≤q)]

def coordinate (i : ι) : Vec q ι := vec q (fun j => if j=i then 1 else 0)

theorem coordinate_decomposition (z : Vec q ι) :
    (∑ i, z i • coordinate q i)=z := by
  ext j
  rw [sum_apply]
  change (∑ i, z i * (if j=i then 1 else 0))=z j
  simp [mul_ite]

theorem coordinate_norm_le (i : ι) : ‖coordinate q i‖ ≤ 1 := by
  by_cases hq : q=∞
  · subst q
    haveI : Nonempty ι := ⟨i⟩
    rw [PiLp.norm_eq_ciSup]
    apply ciSup_le
    intro j
    change ‖(if j=i then (1:ℝ) else 0)‖ ≤ 1
    split_ifs <;> norm_num
  · have hq0 : q≠0 := by
      have h1 : 1≤q := Fact.out
      intro he; rw [he] at h1; norm_num at h1
    have hpos := ENNReal.toReal_pos hq0 hq
    rw [PiLp.norm_eq_sum hpos]
    have he : (∑ j, ‖coordinate q i j‖^q.toReal) = 1 := by
      rw [Finset.sum_eq_single i]
      · change ‖(if i=i then (1:ℝ) else 0)‖^q.toReal=1
        simp
      · intro j hj hjne
        change ‖(if j=i then (1:ℝ) else 0)‖^q.toReal=0
        simp [hjne, Real.zero_rpow hpos.ne']
      · simp
    rw [he, Real.one_rpow]

def gradient (g : Vec q ι → ℝ) (x : Vec q ι) (i : ι) : ℝ :=
  fderiv ℝ g x (coordinate q i)

theorem gradient_dot (g : Vec q ι → ℝ) (x z : Vec q ι) :
    ∑ i, gradient q g x i * z i = fderiv ℝ g x z := by
  conv_rhs => rw [← coordinate_decomposition q z]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  simp [gradient, smul_eq_mul, mul_comm]

theorem gradient_dot_le (g : Vec q ι → ℝ) (hg : LipschitzWith 1 g) (x z : Vec q ι) :
    |∑ i, gradient q g x i * z i| ≤ ‖z‖ := by
  rw [gradient_dot]
  have hl : ‖fderiv ℝ g x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hg
  calc
    _ ≤ ‖fderiv ℝ g x‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by nlinarith [norm_nonneg z]

theorem gradient_powered_le (g : Vec q ι → ℝ) (hg : LipschitzWith 1 g)
    (p : ℝ) (hpq : p.HolderConjugate q.toReal) (x : Vec q ι) :
    ∑ i, |gradient q g x i|^p ≤ 1 :=
  coefficients_powered_le_one q p hpq _ (gradient_dot_le q g hg x)

theorem gradient_endpoint_le [Nonempty ι] (g : Vec ∞ ι → ℝ)
    (hg : LipschitzWith 1 g) (x : Vec ∞ ι) :
    ∑ i, |gradient ∞ g x i| ≤ 1 :=
  coefficients_abs_le_one _ (gradient_dot_le ∞ g hg x)

theorem coordinate_line_derivative (g : Vec q ι → ℝ) (x : Vec q ι)
    (i : ι) (t : ℝ) (hg : DifferentiableAt ℝ g (x+t • coordinate q i)) :
    HasDerivAt (fun s : ℝ => g (x+s • coordinate q i))
      (gradient q g (x+t • coordinate q i) i) t := by
  have hline : HasDerivAt (fun s : ℝ => x+s • coordinate q i) (coordinate q i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (coordinate q i)).const_add x
  exact hg.hasFDerivAt.comp_hasDerivAt t hline

end FarmerJohnson.BoxGradient

#print axioms FarmerJohnson.BoxGradient.coordinate_norm_le
#print axioms FarmerJohnson.BoxGradient.gradient_powered_le
#print axioms FarmerJohnson.BoxGradient.gradient_endpoint_le
#print axioms FarmerJohnson.BoxGradient.coordinate_line_derivative
