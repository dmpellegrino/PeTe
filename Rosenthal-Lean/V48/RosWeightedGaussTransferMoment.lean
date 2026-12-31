import RosWeightedGaussTransferComplexLaw
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

theorem abs_rpow_exp_bound (p : ℝ) (hp : 0 ≤ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |x|^p ≤ 1+A*(Real.exp x+Real.exp (-x)) := by
  obtain ⟨n,hn⟩ := exists_nat_ge p
  refine ⟨(n.factorial:ℝ),by positivity,?_⟩
  intro x
  by_cases hx : |x| ≤ 1
  · have hh := Real.rpow_le_rpow (abs_nonneg x) hx hp
    rw [Real.one_rpow] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hn
    rw [Real.rpow_natCast] at hh
    have hExp := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    have hFac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hPow := (div_le_iff₀ hFac).mp hExp
    have hAbs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos h]; linarith [Real.exp_pos x]
    calc
      _ ≤ |x|^n := hh
      _ ≤ Real.exp |x| *(n.factorial:ℝ) := hPow
      _ ≤ (Real.exp x+Real.exp (-x))*(n.factorial:ℝ) := mul_le_mul_of_nonneg_right hAbs hFac.le
      _ ≤ _ := by rw [mul_comm]; linarith

theorem rosGaussianReal_integrable_rpow (V p : ℝ) (hV : 0 ≤ V) (hp : 0 ≤ p) :
    Integrable (fun z : ℝ => ‖z‖^p) (rosGaussianReal V) := by
  obtain ⟨A,hA,hb⟩ := abs_rpow_exp_bound p hp
  have hpos : Integrable (fun z => Real.exp z) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V 1 hV
  have hneg : Integrable (fun z => Real.exp (-z)) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V (-1) hV
  refine ((integrable_const (1:ℝ)).add ((hpos.add hneg).const_mul A)).mono'
    (((Real.continuous_rpow_const hp).comp continuous_norm).aestronglyMeasurable) ?_
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_eq_abs]
  exact hb z

theorem complexFromPair_rpow_bound (p : ℝ) (hp : 0 ≤ p) (z : ℝ×ℝ) :
    ‖complexFromPair z‖^p ≤ 2^p*(‖z.1‖^p+‖z.2‖^p) := by
  have hnorm : ‖complexFromPair z‖ ≤ ‖z.1‖+‖z.2‖ := by
    unfold complexFromPair
    refine (norm_add_le _ _).trans ?_
    simp [norm_mul]
  have hmax : ‖z.1‖+‖z.2‖ ≤ 2*max ‖z.1‖ ‖z.2‖ := by
    linarith [le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]
  have hh := Real.rpow_le_rpow (norm_nonneg _) (hnorm.trans hmax) hp
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_max_of_le_left (norm_nonneg _))] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)

theorem rosGaussianComplex_integrable_rpow (V p : ℝ) (hV : 0 ≤ V) (hp : 0 ≤ p) :
    Integrable (fun z : ℂ => ‖z‖^p) (rosGaussianComplex V) := by
  unfold rosGaussianComplex
  rw [integrable_map_measure (g := fun z : ℂ => ‖z‖^p) (((Real.continuous_rpow_const hp).comp continuous_norm).aestronglyMeasurable)
    complexFromPair_cont.measurable.aemeasurable]
  change Integrable (fun z : ℝ×ℝ => ‖complexFromPair z‖^p) _
  have h := rosGaussianReal_integrable_rpow (V/2) p (by linarith) hp
  have hf : Integrable (fun z : ℝ×ℝ => ‖z.1‖^p) ((rosGaussianReal (V/2)).prod (rosGaussianReal (V/2))) := by
    simpa only [mul_one] using h.mul_prod (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2)))
  have hg : Integrable (fun z : ℝ×ℝ => ‖z.2‖^p) ((rosGaussianReal (V/2)).prod (rosGaussianReal (V/2))) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2))).mul_prod h
  refine ((hf.add hg).const_mul (2^p)).mono'
    (((Real.continuous_rpow_const hp).comp (continuous_norm.comp complexFromPair_cont)).aestronglyMeasurable) ?_
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact complexFromPair_rpow_bound p hp z

#print axioms rosGaussianReal_integrable_rpow
#print axioms rosGaussianComplex_integrable_rpow
end
end RosWeighted
