import RosWeightedLogGapTransfer
import RosWeightedMinTheoremA

open scoped ENNReal BigOperators
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem RosenthalRevised29Corollary61 (hp : 2 < p.toReal) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ n : ℕ, 0 < n →
      MinBound (fun N => Fits p (K:=ℝ) (logGapWeights p n) 2 N)
        (c*RosLogGap.target p.toReal n) (B*RosLogGap.target p.toReal n) ∧
      MinBound (fun N => Fits p (K:=ℂ) (logGapWeights p n) 2 N)
        (c*RosLogGap.target p.toReal n) (B*RosLogGap.target p.toReal n) ∧
      ∀ i : ℕ, i < n →
        (∃ N : ℕ, minDimension (fun M => Fits p (K:=ℝ) (fun _ : Fin (i+1) => RosLogGap.weights p.toReal n i) 2 M)
           = (N : WithTop ℕ) ∧ (N:ℝ) ≤ B*n) ∧
        (∃ N : ℕ, minDimension (fun M => Fits p (K:=ℂ) (fun _ : Fin (i+1) => RosLogGap.weights p.toReal n i) 2 M)
           = (N : WithTop ℕ) ∧ (N:ℝ) ≤ B*n) := by
  apply RosenthalRevised29Corollary61_from_TheoremA p hp
  obtain ⟨a,ha,hA⟩ := RosenthalV48TheoremA_minimum p hp
  refine ⟨a,ha,?_⟩
  intro eps heps
  obtain ⟨b,hb,hB⟩ := hA eps heps
  exact ⟨b,hb,fun n hn w hw hw1 hm => (hB n hn w hw hw1 hm).1⟩

#print axioms logGap_F
#print axioms logGap_prefix_F
#print axioms RosenthalRevised29Corollary61

end
end RosWeighted
