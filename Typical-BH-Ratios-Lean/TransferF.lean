import NumeratorC
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section
variable {d : ℕ → ℕ} (S : ∀ m, Finset (Fin (d m) → ℕ)) [∀ m, Nonempty ↥(S m)]

theorem numeratorF (hc : Tendsto (fun m => (S m).card) atTop atTop)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun m => (gaussian (Coeff (S m))).real
      {a | ε < |numeratorC m a - 1|}) atTop (𝓝 0) := by
  obtain ⟨r,hr,hr1,h⟩ := numeratorBoundC he
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp hc).const_mul 2
  rw [mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hz
  filter_upwards [h] with m hm
  exact hm (S m)

theorem transferF (hc : Tendsto (fun m => (S m).card) atTop atTop)
    (H : ℕ → ℝ) (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun m =>
    (gaussian (Coeff (S m))).real {a | ε < |denominatorC (H m) a - 1|}) atTop (𝓝 0)) :
    scaledLimit S (fun m => √(H m) / ((S m).card:ℝ)^(1/(2*(m:ℝ)))) 1 := by
  intro ε he
  let δ := min (1/2) (ε/4)
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  have hl := (numeratorF S hc δ hp).add (hv δ hp)
  rw [add_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  have ht := transferC (Λ := S m) hm (H m)
    {x : ℝ | ε < |x-1|} (measurableSet_lt measurable_const (by fun_prop))
  refine ht.le.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le _ _))
  intro a ha
  by_contra h
  exact (not_lt_of_ge (quotientDeviation he (le_of_not_gt (fun h1 => h (.inl h1)))
    (le_of_not_gt (fun h2 => h (.inr h2))))) ha
#print axioms numeratorF
#print axioms transferF
end
end TypicalBH
