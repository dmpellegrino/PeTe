import FarmerJohnson.IntegralNetBlock

open scoped BigOperators NNReal
namespace FarmerJohnson.IntegralBlock
open Rademacher IntegralSigns
noncomputable section
variable {d : ℕ} {S : Type*} [Fintype S] [DecidableEq S]

theorem signEmbedding_norm (x : Fin d → ℝ) : ‖signEmbedding x‖ = ∑ i, |x i| := by
  have hh := signEmbedding_dist x 0
  have hz : signEmbedding (0 : Fin d → ℝ) = 0 := by ext i; simp [signEmbedding,signedSum]
  simpa [hz,dist_zero_right] using hh

theorem graphBlockMap_norm (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (a : S) :
    ‖graphBlockMap v δ a‖ = max (δ/2) (Real.sqrt (∑ i, (v a i)^2)) := by
  rw [graphBlockMap,graphVector_norm v δ hδ]
  simp only [Pi.single_apply]
  simp_rw [apply_ite abs]
  simp [Finset.sum_ite_eq']

theorem graph_test_expected_absolute (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (a : S) :
    (∑ j : Tests S d, weight d j * |test v δ j a|) =
      cubeAverage (v a) abs / 2 + δ/4 := by
  have hpos : (Fintype.card (S → Bool):ℝ) ≠ 0 := ne_of_gt (card_sign_pos (S:=S))
  rw [Fintype.sum_sum_type]
  simp only [weight,test,abs_mul,abs_of_nonneg (by positivity : 0 ≤ δ/2),sign_abs,mul_one]
  simp only [mul_assoc,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold cubeAverage
  field_simp
  ring

theorem graph_radial_domination (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (a : S) :
    ‖graphBlockMap v δ a‖ ≤ 4 * ∑ j : Tests S d, weight d j * |test v δ j a| := by
  rw [graphBlockMap_norm v δ hδ,graph_test_expected_absolute v δ hδ]
  let m := cubeAverage (v a) abs
  let r := Real.sqrt (∑ i,(v a i)^2)
  have h : r / Real.sqrt 3 ≤ m := cube_first_lower (v a)
  have hp : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hm : 0 ≤ m := (div_nonneg (Real.sqrt_nonneg _) hp.le).trans h
  have h' := (div_le_iff₀ hp).mp h
  have h3 : Real.sqrt (3:ℝ) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have h'' := mul_le_mul_of_nonneg_left h3 hm
  change max (δ/2) r ≤ 4*(m/2+δ/4)
  exact max_le (by linarith) (by linarith)

theorem graph_pair_domination (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (a b : S) :
    dist (graphBlockMap v δ a) (graphBlockMap v δ b) ≤
      4 * ∑ j : Tests S d, weight d j * |test v δ j a-test v δ j b| := by
  by_cases h : a=b
  · subst b; simp
  rw [graphBlockMap_dist v δ hδ a b h,tests_expected v δ hδ a b h]
  let u : Fin d → ℝ := fun i => v a i-v b i
  let m := cubeAverage u abs
  let r := Real.sqrt (∑ i,(u i)^2)
  have h : r / Real.sqrt 3 ≤ m := cube_first_lower u
  have hp : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hm : 0 ≤ m := (div_nonneg (Real.sqrt_nonneg _) hp.le).trans h
  have h' := (div_le_iff₀ hp).mp h
  have h3 : Real.sqrt (3:ℝ) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have h'' := mul_le_mul_of_nonneg_left h3 hm
  change max δ r ≤ 4*(m/2+δ/4)
  exact max_le (by linarith) (by linarith)

omit [Fintype S] [DecidableEq S] in
theorem graph_test_radial (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (a : S)
    (h : δ/2 ≤ ∑ i, |v a i|) (j : Tests S d) :
    |test v δ j a| ≤ ‖signEmbedding (v a)‖ := by
  rw [signEmbedding_norm]
  cases j with
  | inl r =>
    have hh := signedSum_difference_le (v a) 0 r
    simpa [test,signedSum] using hh
  | inr r => simpa [test,abs_mul,abs_of_nonneg (by positivity : 0 ≤ δ/2),sign_abs] using h

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.signEmbedding_norm
#print axioms FarmerJohnson.IntegralBlock.graphBlockMap_norm
#print axioms FarmerJohnson.IntegralBlock.graph_test_expected_absolute
#print axioms FarmerJohnson.IntegralBlock.graph_radial_domination
#print axioms FarmerJohnson.IntegralBlock.graph_pair_domination
#print axioms FarmerJohnson.IntegralBlock.graph_test_radial
