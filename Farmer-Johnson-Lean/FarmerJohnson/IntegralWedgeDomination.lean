import FarmerJohnson.IntegralWedgeSigns
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher IntegralSigns
noncomputable section
variable {J Ω X Y : Type*} [Fintype J] [DecidableEq J] [Fintype Ω]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]

def glWeight (μ : Ω → ℝ) (r : Ω × (J → Bool)) : ℝ :=
  μ r.1 * (Fintype.card (J → Bool):ℝ)⁻¹

def glScalar (lab : X → J) (g : Ω → X → ℝ) (r : Ω × (J → Bool)) (x : X) : ℝ :=
  sign (r.2 (lab x)) * g r.1 x / 2

theorem glWeight_sum (μ : Ω → ℝ) (hμ : ∑ ω, μ ω = 1) :
    ∑ r : Ω × (J → Bool), glWeight μ r = 1 := by
  have hpos := card_sign_pos (S:=J)
  rw [Fintype.sum_prod_type]
  simp only [glWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [mul_comm (Fintype.card (J → Bool):ℝ) _, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  exact hμ

omit [Fintype J] [DecidableEq J] [Fintype Ω] in
theorem glScalar_contraction (lab : X → J) (g : Ω → X → ℝ) (R : X → ℝ)
    (hR : ∀ ω x, |g ω x| ≤ R x)
    (hs : ∀ ω x y, lab x=lab y → |g ω x-g ω y| ≤ dist x y)
    (hc : ∀ x y, lab x≠lab y → max (R x) (R y) ≤ dist x y)
    (r : Ω × (J → Bool)) : LipschitzWith 1 (glScalar lab g r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,glScalar,← sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  by_cases hxy : lab x = lab y
  · rw [hxy, ← mul_sub, abs_mul, sign_abs, one_mul]
    linarith [hs r.1 x y hxy,dist_nonneg (x:=x) (y:=y)]
  · have h1 := (le_max_left (R x) (R y)).trans (hc x y hxy)
    have h2 := (le_max_right (R x) (R y)).trans (hc x y hxy)
    have h3 := abs_sub (sign (r.2 (lab x))*g r.1 x) (sign (r.2 (lab y))*g r.1 y)
    simp only [abs_mul, sign_abs, one_mul] at h3
    linarith [hR r.1 x,hR r.1 y]

omit [PseudoMetricSpace X] in
theorem glScalar_expect (lab : X → J) (g : Ω → X → ℝ) (μ : Ω → ℝ) (x y : X) :
    ∑ r : Ω × (J → Bool), glWeight μ r * |glScalar lab g r x - glScalar lab g r y| =
      ∑ ω, μ ω * signMean (fun r => |sign (r (lab x))*g ω x-sign (r (lab y))*g ω y|) / 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω hω
  simp only [glWeight, glScalar, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold signMean
  rw [← Finset.mul_sum]
  simp_rw [← Finset.sum_div]
  ring

theorem finite_wedge_summing (T : X → Y) (lab : X → J) (g : Ω → X → ℝ)
    (R : X → ℝ) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hprob : ∑ ω, μ ω=1)
    (hR : ∀ ω x, |g ω x| ≤ R x)
    (hs : ∀ ω x y, lab x=lab y → |g ω x-g ω y| ≤ dist x y)
    (hc : ∀ x y, lab x≠lab y → max (R x) (R y) ≤ dist x y)
    (hS : ∀ x y, lab x=lab y → dist (T x) (T y) ≤ 4 * ∑ ω, μ ω * |g ω x-g ω y|)
    (hC : ∀ x y, lab x≠lab y → dist (T x) (T y) ≤ 4 * ∑ ω, μ ω * (|g ω x|+|g ω y|)) :
    Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 := by
  apply Summing.piLExtended_one_le_of_finite_domination T 16 (by norm_num) (glWeight μ)
    (fun r => mul_nonneg (hμ r.1) (by positivity)) (glWeight_sum μ hprob) (glScalar lab g)
    (glScalar_contraction lab g R hR hs hc)
  intro x y
  rw [glScalar_expect]
  by_cases hxy : lab x = lab y
  · simp_rw [hxy,signMean_same]
    have hh := hS x y hxy
    have hn : 0 ≤ ∑ ω, μ ω * |g ω x-g ω y| := Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (abs_nonneg _)
    rw [← Finset.sum_div]
    linarith
  · have he (ω : Ω) := signMean_cross (lab x) (lab y) hxy (g ω x) (g ω y)
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun ω _ =>
      mul_le_mul_of_nonneg_left (he ω) (hμ ω))
    simp_rw [← mul_div_assoc, ← Finset.sum_div] at hh
    rw [← Finset.sum_div]
    linarith [hC x y hxy]
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.glWeight_sum
#print axioms FarmerJohnson.IntegralBlock.glScalar_contraction
#print axioms FarmerJohnson.IntegralBlock.glScalar_expect
#print axioms FarmerJohnson.IntegralBlock.finite_wedge_summing
