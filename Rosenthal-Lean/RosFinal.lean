import RosGaussian
open scoped ENNReal
open RosMain
namespace RosFinal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

def Conclusion (p : ℝ≥0∞) : Prop :=
    ∃ D₀ H : ℝ, 1 ≤ D₀ ∧ 1 ≤ H ∧ ∀ D ≥ D₀, ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Optimal p ℝ n w D c H ∧ Optimal p ℂ n w D c H

theorem from_sections (hp : 2 < p.toReal)
    (hs : ∃ C : ℝ, 1 ≤ C ∧ RosMiddle.Sections p.toReal C) : Conclusion p := by
  obtain ⟨D₀,H,hD,hH,hu⟩ := upper_sections p hp hs
  refine ⟨D₀,H,hD,hH,?_⟩
  intro D hd
  obtain ⟨c,hc,hl⟩ := RosJS.lower hp (hD.trans hd)
  refine ⟨c,hc,?_⟩
  intro n hn w hw hw'
  obtain ⟨N,hN,hr,hz⟩ := hu D hd n hn w hw
  exact ⟨least p hr hN (fun M hf => hl n M hn w hw hw' (.inl hf)),
         least p hz hN (fun M hf => hl n M hn w hw hw' (.inr hf))⟩

theorem theoremA {c : ℝ} (hp : 2 < p.toReal) (hc : 0 < c)
    (flm : RosEuclid.FLM p.toReal c) : Conclusion p :=
  from_sections hp (RosEuclid.euclidean hp hc flm)

theorem gaussian_route (hp : 2 < p.toReal)
    (hg : RosGaussian.GaussianInput p.toReal) : Conclusion p :=
  from_sections hp (RosGaussian.sections hp hg)
#print axioms theoremA
#print axioms gaussian_route
end RosFinal
