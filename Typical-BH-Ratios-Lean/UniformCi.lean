import Proposition65
import NumeratorC
import RareC
namespace TypicalBH
open Filter Real Radial MeasureTheory

theorem uniformCi {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (uniformSphere (volume : Measure (Coeff (full m n)))).real
        {x | ε < |√(height m n) / ((full m n).card:ℝ)^(1/(2*(m:ℝ))) * sphereRatio m x - 1|} ≤ η := by
  let δ := min (1/2) (ε/4)
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨r,hr,hr1,hb⟩ := numeratorBoundC hp
  filter_upwards [hb,rareC (A := 1) hr hr1,upperSmall65 one_pos (half_pos hη),
    proposition65prob hp (half_pos hη),eventually_gt_atTop (0:ℕ)] with m hnum hr' hs hv hm
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  let Λ := full m n
  have hu := (hnum Λ).trans ((hr' n hn).trans (hs n hn))
  have ht := transferC (Λ := Λ) hm (height m n)
    {x : ℝ | ε < |x-1|} (measurableSet_lt measurable_const (by fun_prop))
  have h : (gaussian (Coeff Λ)).real {a | δ < |denominatorC (height m n) a - 1|} ≤ η/2 := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hv n hn)
    intro a ha
    exact le_of_lt (show δ < |denominatorC (height m n) a - 1| from ha)
  refine ht.le.trans (le_trans ?_ ((add_le_add hu h).trans_eq (add_halves η)))
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro a ha
  by_contra hbad
  exact (not_lt_of_ge (quotientDeviation he (le_of_not_gt (fun h1 => hbad (.inl h1)))
    (le_of_not_gt (fun h2 => hbad (.inr h2))))) ha
#print axioms uniformCi
end TypicalBH
