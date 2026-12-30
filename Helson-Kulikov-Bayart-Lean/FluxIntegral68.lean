import FluxPoint68
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial AddCircle Filter
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
theorem compact_deriv68 (F G : ℝ → (Fin n → UnitAddCircle) → ℝ)
    (t : ℝ) (ht : 0 < t) (cf : Continuous F.uncurry)
    (hg : ContinuousOn G.uncurry (Metric.closedBall t (t/2) ×ˢ Set.univ))
    (hd : ∀ x s, 0 < s → HasDerivAt (fun y => F y x) (G s x) s) :
    HasDerivAt (fun y => ∫ x, F y x ∂torusLaw67 n) (∫ x, G t x ∂torusLaw67 n) t := by
  have he : 0 < t/2 := by positivity
  have hz (s : ℝ) (hs : s ∈ Metric.closedBall t (t/2)) : 0 < s := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hs
    linarith
  have hf (s : ℝ) : Continuous (F s) := cf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t (t/2)).prod isCompact_univ).bddAbove_image hg.norm
  have hgt : Continuous (G t) := by
    apply hg.comp_continuous (continuous_const.prodMk continuous_id)
    exact fun x => ⟨Metric.mem_closedBall_self he.le, Set.mem_univ x⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torusLaw67 n) (F := F)
    (F' := G) (bound := fun _ => C) he (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    ((hf t).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    hgt.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with x s hs
    exact hC ⟨(s,x), ⟨Metric.ball_subset_closedBall hs, Set.mem_univ x⟩, rfl⟩
  filter_upwards with x s hs
  exact hd x s (hz s (Metric.ball_subset_closedBall hs))

theorem rate_cont68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hp : 0 < ρ)
    (j : Fin n) (t : ℝ) (ht : 0 < t) :
    ContinuousOn (fluxRate68 P r ρ j).uncurry (Metric.closedBall t (t/2) ×ˢ Set.univ) := by
  have he : 0 < t/2 := by positivity
  have hz (s : ℝ) (hs : s ∈ Metric.closedBall t (t/2)) : 0 < s := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hs
    linarith
  have cw (a : ℝ) : Continuous (Function.uncurry (fun s x => (radialNorm65 P j s x+ρ)^a)) :=
    ((radial_cont67 P j).add continuous_const).rpow_const
      (fun _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hp).ne')
  have cv (Q : MvPolynomial (Fin n) ℂ) := Q.continuous_eval.comp (point_cont67 j)
  have cj := (continuous_apply j).comp (point_cont67 j)
  have cb := cj.mul (cv (pderiv j P))
  have cc := (cj.pow 2).mul (cv (pderiv j (pderiv j P)))
  have cr := Complex.continuous_re.comp ((Complex.continuous_conj.comp (cv P)).mul cc)
  have ch := cross_cont67 P j
  exact continuousOn_const.mul
      ((((continuous_const.mul (cw _)).continuousOn.mul
        (ch.continuousOn.div continuousOn_fst (fun x hx => (hz x.1 hx.1).ne'))).mul
          ch.continuousOn).add ((cw _).continuousOn.mul
        ((((cb.norm.pow 2).add ch).add cr).continuousOn.div
          (continuousOn_const.mul continuousOn_fst)
          (fun x hx => mul_ne_zero (by norm_num) (hz x.1 hx.1).ne'))))

theorem flux_integral68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hp : 0 < ρ)
    (j : Fin n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (flux67 P r ρ j) (∫ x, fluxRate68 P r ρ j t x ∂torusLaw67 n) t := by
  let F := fun s x => 2*r*(radialNorm65 P j s x+ρ)^(r/2-1)*cross67 P j s x
  let G := fluxRate68 P r ρ j
  have cw (a : ℝ) : Continuous (Function.uncurry (fun s x => (radialNorm65 P j s x+ρ)^a)) :=
    ((radial_cont67 P j).add continuous_const).rpow_const
      (fun _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hp).ne')
  have cf : Continuous F.uncurry :=
    (continuous_const.mul (cw _)).mul (cross_cont67 P j)
  exact compact_deriv68 F G t ht cf (rate_cont68 P r ρ hp j t ht)
    (fun x s hs => flux_point68 P r ρ hp j x s hs)
#print axioms flux_integral68
end Helson
