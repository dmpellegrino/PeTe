import PairNormalD
namespace TypicalBH
open MeasureTheory Radial ProbabilityTheory
open scoped RealInnerProductSpace

theorem flipD {ι : Type} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, |s i| = 1) :
    MeasurePreserving (fun a : EuclideanSpace ℝ ι =>
      (WithLp.toLp 2 (fun i => s i * a i) : EuclideanSpace ℝ ι))
      (gaussian (EuclideanSpace ℝ ι)) (gaussian (EuclideanSpace ℝ ι)) := by
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun a => WithLp.toLp 2 (fun i => s i * a i)
  have hm : Measurable F := by
    apply Continuous.measurable
    unfold F
    fun_prop
  have hi (x t : EuclideanSpace ℝ ι) : ⟪F x, t⟫ = ⟪x, F t⟫ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [F, RCLike.inner_apply]
    ring
  have hn (t : EuclideanSpace ℝ ι) : ‖F t‖ = ‖t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp [F, norm_mul, Real.norm_eq_abs, hs]
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [hi]
  rw [← charFun_apply, gaussCF, gaussCF, hn]
#print axioms flipD
end TypicalBH
