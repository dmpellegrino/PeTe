import CauchyC
import HaarC
import ScalarC
import ModeC
import MarkovC
import KernelScale
namespace TypicalBH
open Torus Moments MeasureTheory Real Filter
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem lemma63 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
      (μ n).real {u | 1/log m < ‖Q (full m n) u‖ / (full m n).card} ≤
        exp (-(1-ε)*height m n) := by
  filter_upwards [kernelScale he,eventually_ge_atTop 2] with m hs hm
  intro n hn
  have hlog : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have hn0 : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<(log m)^2) hn)
  have hN : 0 < ((full m n).card:ℝ) := by
    rw [full_card _ _ hn0]; exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨k,hk,he'⟩ := hs n hn
  let r := (m:ℝ)/(m+n)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r < 1 := (div_lt_one (by positivity)).mpr (by simp [hn0])
  have hr1 := sub_pos.mpr h1
  let f := fun z : Circle => kerC r z ^ (2*k)
  have hf : Continuous f := (kerCont hr h1).pow _
  have hp (z : Circle) : 0 ≤ f z := by unfold f kerC; positivity
  let c := 4*((m:ℝ)+1)^2 * log m
  have hc : 0 < c := by unfold c; positivity
  refine le_trans ?_ he'
  refine (phaseMarkov f hf hp _ (pow_pos hc (2*k)) ?_).trans ?_
  · intro u hu
    have hq := (div_lt_div_iff₀ hlog hN).mp hu
    have ht := modeC m n (by omega) hn0
    rw [← full_card m n hn0] at ht
    have hb : 1 ≤ c*((1-r)^n*r^m*‖Q (full m n) u‖) := by
      refine ht.trans ?_
      calc
        _ ≤ 4*((m:ℝ)+1)^2 * (‖Q (full m n) u‖ * log m) * r^m * (1-r)^n := by
          have : ((full m n).card:ℝ) ≤ ‖Q (full m n) u‖ * log m := by linarith
          gcongr
        _ = _ := by unfold c; ring
    have hpow := one_le_pow₀ hb (n := 2*k)
    rw [mul_pow] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_left (kernelMoment m k u hr h1)
      (pow_nonneg hc.le _))
  · rw [kernelProduct n f hf]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (integral_nonneg hp)
    simp only [f,kerPow h1]
    exact scalarC circleProb (show 0 < r/(1-r)^2 by positivity) hk
#print axioms lemma63
end
end TypicalBH
