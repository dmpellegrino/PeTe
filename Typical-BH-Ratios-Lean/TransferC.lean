import QuotientC
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial

def gaussianLimitC (d : ℕ → ℕ) (f : ∀ m, Coeff (full m (d m)) → ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun m =>
    (gaussian (Coeff (full m (d m)))).real {a | ε < |f m a - 1|}) atTop (𝓝 0)

theorem normalizedFromGaussian (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hu : gaussianLimitC d (fun m => numeratorC m))
    (hv : gaussianLimitC d (fun m => denominatorC (height m (d m)))) :
    normalizedFull d := by
  intro ε he
  let δ := min (1/2) (ε/4)
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  have hl := (hu δ hp).add (hv δ hp)
  rw [add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  have ht := transferC (Λ := full m (d m)) hm (height m (d m))
    {x : ℝ | ε < |x-1|} (measurableSet_lt measurable_const (by fun_prop))
  rw [full_card _ _ (NeZero.pos _)] at ht
  refine ht.le.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  intro a ha
  by_contra h
  exact (not_lt_of_ge (quotientDeviation he (le_of_not_gt (fun h1 => h (.inl h1)))
    (le_of_not_gt (fun h2 => h (.inr h2))))) ha
#print axioms normalizedFromGaussian
end TypicalBH

