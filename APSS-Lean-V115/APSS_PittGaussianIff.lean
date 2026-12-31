import APSS_PittCLM
import APSS_PittGaussianCompact

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Every positive finite absolute power of a standard real Gaussian has a finite integral. -/
theorem pitt_gaussian_abs_pow_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => |x| ^ r) (gaussianReal 0 1) := by
  have H := memLp_id_gaussianReal' (μ := 0) (v := 1) (ENNReal.ofReal r)
    ENNReal.ofReal_ne_top
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using H.integrable_norm_rpow
    (by simp [hr]) ENNReal.ofReal_ne_top

/-- An iid array with standard Gaussian marginals satisfies the hypotheses
of the probabilistic Pitt bound, with a constant independent of the array. -/
theorem pitt_gaussian_preserves_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) :
    ∀ᵐ ω ∂μ, ∃ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      ∀ x i, R x i = ∑' j, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * g i j ω * x j := by
  let r := absorptionExponent p q
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _)
  let J := ∫ x : ℝ, |x| ^ r ∂gaussianReal 0 1
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  let K := J ^ (1/r)
  have hK : 0 ≤ K := Real.rpow_nonneg hJ _
  have hKr : K ^ r = J := by
    dsimp only [K]
    rw [← Real.rpow_mul hJ, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hi (i j : ℕ) : Integrable (fun ω => |g i j ω| ^ r) μ := by
    apply (integrable_map_measure (g := fun x : ℝ => |x| ^ r)
      ((continuous_abs.rpow_const (fun _ => Or.inr hr.le)).aestronglyMeasurable) (hg i j).aemeasurable).mp
    rw [hlaw]
    exact pitt_gaussian_abs_pow_integrable hr
  have hm (i j : ℕ) : (∫ ω, |g i j ω| ^ r ∂μ) ≤ K ^ r := by
    rw [hKr]
    change _ ≤ ∫ x : ℝ, |x| ^ r ∂gaussianReal 0 1
    rw [← hlaw i j, integral_map (hg i j).aemeasurable
      ((continuous_abs.rpow_const (fun _ => Or.inr hr.le)).aestronglyMeasurable)]
  have hc (i j : ℕ) : (∫ ω, g i j ω ∂μ) = 0 := by
    have E := integral_map (μ := μ) (hg i j).aemeasurable (f := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable
    rw [hlaw, integral_id_gaussianReal] at E
    exact E.symm
  obtain ⟨C,hC,H⟩ := pitt_probabilistic_clm hq hqp
  obtain ⟨_,_,H⟩ := H Ω μ T g K hK hg hind hi hm hc
  filter_upwards [H] with ω hω
  obtain ⟨R,_,hR⟩ := hω
  exact ⟨R,hR⟩

theorem pitt_gaussian_compact_counterexample {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      IsCompactOperator T ∧
      μ {ω | ¬ ∃ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
          lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
        ∀ x i, R x i = ∑' j, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * g i j ω * x j} = 1 := by
  have hq := hp.trans hpq
  obtain ⟨T,hT,hform⟩ := pitt_diag_exists_compact_clm hp hpq
  refine ⟨T,hT,?_⟩
  have hind' : iIndepFun (fun i : ℕ => g i i) μ :=
    hind.precomp (g := fun i : ℕ => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  have H := pitt_diag_gaussian_no_clm μ (fun i => g i i)
    (fun i => hg i i) hind' (fun i => hlaw i i) hp hq
  have hs (ω : Ω) (x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) (i : ℕ) :
      (∑' j, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * g i j ω * x j) =
        pittDiagWeight i * g i i ω * x i := by
    rw [tsum_eq_single i]
    · rw [hform,lp.single_apply_self,mul_one]
    · intro j hj
      rw [hform,lp.single_apply_ne _ _ _ (Ne.symm hj),mul_zero,zero_mul,zero_mul]
  apply le_antisymm
  · simpa using measure_mono (μ := μ) (Set.subset_univ _)
  · rw [← H]
    apply measure_mono
    intro ω hω ⟨R,hR⟩
    exact hω ⟨R,fun x i => (hR x i).trans (hs ω x i)⟩

/-- For a given array of independent standard Gaussians, preservation of
boundedness for every fixed operator is equivalent to the Pitt range. -/
theorem pitt_gaussian_preserves_bounded_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    (∀ (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)),
      ∀ᵐ ω ∂μ, ∃ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
        ∀ x i, R x i = ∑' j, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * g i j ω * x j) ↔
    q < p := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨T,_,hT⟩ := pitt_gaussian_compact_counterexample μ g hg hind hlaw hp h
    have E := ae_iff.mp (H T)
    rw [hT] at E
    exact one_ne_zero E
  · intro h T
    exact pitt_gaussian_preserves_bounded μ g hg hind hlaw hq h T

#print axioms pitt_gaussian_abs_pow_integrable
#print axioms pitt_gaussian_preserves_bounded
#print axioms pitt_gaussian_compact_counterexample
#print axioms pitt_gaussian_preserves_bounded_iff
end
end APSS
