import StripTrace
import StripDerivative
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_integrable {P : ℝ → ℝ} (cp : Continuous P) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun y => P y/y) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact cp.continuousOn.div continuousOn_id (fun y hy => (ha.trans_le hy.1).ne')

theorem strip_exterior {M V P : ℝ → ℝ} {c a b d T : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (cm : Continuous M) (cv : Continuous V) (cp : Continuous P)
    (dm : ∀ y, HasDerivAt M (V y) y) (hp : ∀ y, |V y| ≤ P y)
    (mc : M c = 0) (md : M d = 0)
    (h : T ≤ (∫ y in a..b, P y/y) + M a/a + M b/b) :
    T + (∫ y in c..a, M y/y^2) ≤ (∫ y in c..d, P y/y) + ∫ y in b..d, M y/y^2 := by
  have ha := hc.trans_le hca
  have hb := ha.trans_le hab
  have hl := (abs_le.mp (strip_trace hc hca cm cv cp dm hp)).2
  have hu := (abs_le.mp (strip_trace hb hbd cm cv cp dm hp)).1
  rw [mc,zero_div] at hl
  rw [md,zero_div] at hu
  rw [← integral_add_adjacent_intervals (strip_integrable cp hc (hca.trans hab))
    (strip_integrable cp hb hbd), ← integral_add_adjacent_intervals
    (strip_integrable cp hc hca) (strip_integrable cp ha hab)]
  linarith only [hl,hu,h]

#print axioms strip_integrable
#print axioms strip_exterior
end Helson
