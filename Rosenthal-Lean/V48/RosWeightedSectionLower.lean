import RosWeightedSectionProbability
import RosWeightedSectionProbabilityDimension
import RosWeightedGeomMainBound
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem sectionDim_lower (hp : 2 < p.toReal) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ), 0 < n → ∀ w : Fin n → ℝ,
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → a*geomR p w ≤ (sectionDim p w : ℝ) := by
  obtain ⟨c,hc,hprob⟩ := section_probability p hp
  obtain ⟨a,ha,hdim⟩ := section_probability_dimension c hc
  refine ⟨a/2,by positivity,?_⟩
  intro n hn w hw hw1
  let R := max ((n:ℝ)^(2/p.toReal)) (∑ i,(w i)^2)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hR : 1 ≤ R := (Real.one_le_rpow hn1 (by positivity)).trans (le_max_left _ _)
  have hg : geomR p w ≤ 2*R := by
    unfold geomR
    have h1 : (n:ℝ)^(2/p.toReal) ≤ R := le_max_left _ _
    have h2 : ∑ i,(w i)^2 ≤ R := le_max_right _ _
    linarith
  have hle : a/2*geomR p w ≤ a*R := by nlinarith [mul_le_mul_of_nonneg_left hg ha.le]
  apply hle.trans
  rcases hdim R hR with h|⟨k,hk,hbudget⟩
  · have hh : 1 ≤ sectionDim p w := sectionDim_max p w (section_one p (by linarith) n hn w hw hw1)
    exact h.trans (by exact_mod_cast hh)
  · have hfit : SectionFits p w 2 k := hprob n k hn w hw hw1 hbudget
    exact hk.trans (by exact_mod_cast sectionDim_max p w hfit)
#print axioms sectionDim_lower
end
end RosWeighted
