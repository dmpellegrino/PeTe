import LPChunks.Interlace
import LPChunks.AnalyticStageContract

namespace PTHeight

/- The analytic input of the finite grid argument is a theorem, not an
additional assumption. Check this conversion before importing the grid. -/
set_option maxHeartbeats 400000 in
theorem analytic_stage_contract_proved (M d : ℕ) : AnalyticStageContract M d :=
  fun J a s ha hM hJ q R u ω hq hR hu hus hs1 hw hw1 =>
    PTInterlace.interlace (M := M) (d := d) (J := J) a s ha hM hJ
      q R u ω hq hR hu hus hs1 hw hw1

#print axioms analytic_stage_contract_proved

end PTHeight

