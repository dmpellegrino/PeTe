import BernoulliLSV12
import LSGroupingV12
import LSScalingV12
import GrossTheoremAV12
import GrossNoiseRangeV12

namespace CyclicBH
open Filter Topology

theorem bernoulliLogSobolev_all (r a b : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bernoulliEntropy r a b ≤ bernoulliLSConstant r*r*(1-r)*(a-b)^2 := by
  by_cases h : r ≤ 1/2
  · exact bernoulliLogSobolev r a b hr h ha hb
  · have H := bernoulliLogSobolev (1-r) b a (by linarith) (by linarith) hb ha
    rw [bernoulliLSConstant_symm r hr hr1] at H
    unfold bernoulliEntropy at H ⊢
    have he : 1-(1-r) = r := by ring
    rw [he] at H
    convert H using 1 <;> ring

theorem uniformLSI_twoValue (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (g : ZMod q → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ z, g z = a ∨ g z = b) :
    uniformEntropy q (fun x => (g x)^2) ≤ 4*gammaPotts q*uniformVariance q g :=
  uniformLSI_twoValue_from_bernoulli q hq
    (fun r a b hr hr1 ha hb => bernoulliLogSobolev_all r a b hr hr1 ha hb)
    g a b ha hb hg

/-- Sharp complete-graph LSI for the uniform q-point law, for all real f. -/
theorem uniformLSI_sharp (q : ℕ) [NeZero q] (hq : 2 ≤ q) (f : ZMod q → ℝ) :
    uniformEntropy q (fun x => (f x)^2) ≤ 4*gammaPotts q*uniformVariance q f :=
  uniformLSI_of_twoValueReduction q (4*gammaPotts q) (by have h := gammaPotts_pos q hq; positivity)
    (uniformLSI_twoValue q hq) f

theorem positivePottsLSI_sharp (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    PositivePottsLSI q (gammaPotts q) :=
  fun f _ => uniformLSI_sharp q hq f

/-- Proposition 3.1 for every q>=2 and every permitted real noise level. -/
theorem sharpRealPottsHC (q n : ℕ) [NeZero q] (hq : 2 ≤ q)
    (p ρ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hρ : 0 ≤ ρ)
    (hρ2 : ρ ≤ (p-1)^(gammaPotts q)) :
    RealPottsHC q n p ρ :=
  grossPottsHC_from_LSI_le q n hq (positivePottsLSI_sharp q hq) p ρ hp hp2 hρ hρ2

/-- The exact recurrence in Proposition 4.3, without auxiliary hypotheses. -/
theorem optimalUniformBH_sharpRecurrence (q d m : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hm : 2 ≤ m) (hmd : m ≤ d) :
    optimalUniformBH q d ≤ optimalUniformBH q m *
      (((m:ℝ)+1)/(m-1))^(gammaPotts q*((d:ℝ)-m)) * (Nat.choose (2*d) (2*m):ℝ) := by
  apply optimalUniformBH_recurrenceSharp q d m hq hm hmd
  intro n
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 < 2*(m:ℝ)/(m+1) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hp2 : 2*(m:ℝ)/(m+1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact grossPottsHC_from_LSI q n hq (positivePottsLSI_sharp q hq) _ hp hp2

/-- THEOREM A (Pellegrino--Raposo), for every finite cyclic alphabet. -/
theorem cyclicBH_TheoremA (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in atTop,
      optimalUniformBH q d ≤ Real.exp
        (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
          K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) :=
  optimalUniformBH_sharp_from_LSI q hq (positivePottsLSI_sharp q hq)

end CyclicBH
