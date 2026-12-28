import FarmerJohnson.IntegralSigns
import FarmerJohnson.GeneralDomination

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher IntegralSigns
noncomputable section
variable {S Y : Type*} [Fintype S] [DecidableEq S]
variable {d : ℕ}

abbrev Tests (S : Type*) (d : ℕ) := (Fin d → Bool) ⊕ (S → Bool)

def weight (d : ℕ) (j : Tests S d) : ℝ :=
  match j with
  | Sum.inl _ => (1/2:ℝ)*((2:ℝ)^d)⁻¹
  | Sum.inr _ => (1/2:ℝ)*(Fintype.card (S → Bool):ℝ)⁻¹

def test (v : S → Fin d → ℝ) (δ : ℝ) (j : Tests S d) (x : S) : ℝ :=
  match j with
  | Sum.inl r => signedSum (v x) r
  | Sum.inr r => (δ/2) * sign (r x)

theorem card_sign_pos : 0 < (Fintype.card (S → Bool):ℝ) := by
  haveI : Nonempty (S → Bool) := ⟨fun _ => false⟩
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (S → Bool))

theorem weight_nonneg (j : Tests S d) : 0 ≤ weight d j := by
  cases j <;> simp only [weight] <;> positivity

theorem weight_total : ∑ j : Tests S d, weight d j = 1 := by
  have hpos : (Fintype.card (S → Bool):ℝ) ≠ 0 := ne_of_gt (card_sign_pos (S:=S))
  rw [Fintype.sum_sum_type]
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  field_simp
  ring

omit [Fintype S] in
theorem test_contraction [PseudoMetricSpace S] (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ x y, dist x y = ∑ i, |v x i-v y i|)
    (hs : ∀ x y : S, x ≠ y → δ ≤ dist x y) (j : Tests S d) :
    LipschitzWith 1 (test v δ j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  cases j with
  | inl r =>
    rw [hd]
    exact signedSum_difference_le (v x) (v y) r
  | inr r =>
    by_cases hxy : x=y
    · subst y; simp
    change |δ/2 * sign (r x)-δ/2*sign (r y)| ≤ dist x y
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ/2)]
    have h : |sign (r x)-sign (r y)| ≤ 2 := by
      calc
        _ ≤ |sign (r x)|+|sign (r y)| := abs_sub _ _
        _ = 2 := by rw [sign_abs,sign_abs]; norm_num
    exact (show δ/2 * |sign (r x)-sign (r y)| ≤ δ by
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ δ/2 by positivity)]).trans (hs _ _ hxy)

theorem tests_expected (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (x y : S) (hne : x ≠ y) :
    (∑ j : Tests S d, weight d j * |test v δ j x-test v δ j y|) =
      cubeAverage (fun i => v x i-v y i) abs / 2 + δ/4 := by
  have hpos : (Fintype.card (S → Bool):ℝ) ≠ 0 := ne_of_gt (card_sign_pos (S:=S))
  rw [Fintype.sum_sum_type]
  simp only [weight,test,signedSum_sub,← mul_sub (δ/2),abs_mul,
     abs_of_nonneg (by positivity : 0 ≤ δ/2)]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [abs_sign_diff_sum hne]
  unfold cubeAverage
  field_simp
  ring

theorem finite_block_summing [PseudoMetricSpace S] [PseudoMetricSpace Y] (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ x y, dist x y = ∑ i, |v x i-v y i|)
    (hs : ∀ x y : S, x ≠ y → δ ≤ dist x y)
    (T : S → Y)
    (hT : ∀ x y, x ≠ y → dist (T x) (T y) ≤
      max δ (Real.sqrt (∑ i, (v x i-v y i)^2))) :
    Summing.piLExtended T 1 ≤ ENNReal.ofReal 4 := by
  apply Summing.piLExtended_one_le_of_finite_domination T 4 (by norm_num)
    (weight d) weight_nonneg weight_total (test v δ)
    (fun j => test_contraction v δ hδ hd hs j)
  intro x y
  by_cases hxy : x=y
  · subst y; simp
  rw [tests_expected v δ hδ x y hxy]
  let a : Fin d → ℝ := fun i => v x i-v y i
  let m := cubeAverage a abs
  let r := Real.sqrt (∑ i, (a i)^2)
  have h : r / Real.sqrt 3 ≤ m := cube_first_lower a
  have hp : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hm : 0 ≤ m := (div_nonneg (Real.sqrt_nonneg _) hp.le).trans h
  have h' := (div_le_iff₀ hp).mp h
  have h3 : Real.sqrt (3:ℝ) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have h'' := mul_le_mul_of_nonneg_left h3 hm
  have hmax : max δ r ≤ 4*(m/2+δ/4) :=
    max_le (by linarith) (by linarith)
  exact (hT x y hxy).trans hmax

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.card_sign_pos
#print axioms FarmerJohnson.IntegralBlock.weight_nonneg
#print axioms FarmerJohnson.IntegralBlock.weight_total
#print axioms FarmerJohnson.IntegralBlock.test_contraction
#print axioms FarmerJohnson.IntegralBlock.tests_expected
#print axioms FarmerJohnson.IntegralBlock.finite_block_summing
