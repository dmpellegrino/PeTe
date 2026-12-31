import RosWeightedIncidenceExponent
import RosWeightedTargetCount
open Finset
namespace RosWeighted

/-- Real cutoff B avoids a floor-error in the target-count bound. -/
theorem truncated_binomial_real (M b : ℕ) (hb : b ≤ M) (x B : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hbB : (b : ℝ) ≤ B) (hMx : (M : ℝ)*x ≤ B) :
    (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) ≤ Real.exp (B*(1-Real.log x)) := by
  have hp := pow_pos hx b
  have h := (le_div_iff₀ hp).mpr (truncated_binomial M b hb x hx hx1)
  calc
    _ ≤ Real.exp ((M : ℝ)*x) / x^b := h
    _ ≤ Real.exp B / x^b := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hMx) hp.le
    _ = Real.exp (B - (b:ℝ)*Real.log x) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hl := Real.log_nonpos hx.le hx1
      have hm := mul_le_mul_of_nonpos_right hbB hl
      nlinarith

/-- The three counting factors are bounded by a summable exponential.
The assumptions express the inequalities in the manuscript using T=log r,
L=log(r/u), r=2*k and B=r*h/C. -/
theorem incidence_numeric_decay (M b k h : ℕ) (hb : b ≤ M)
    (hM : 0 < M) (hh : 0 < h) (hk : 0 < k) (u x p d T L C : ℝ)
    (hu : 0 ≤ u) (hx : 0 < x) (hx1 : x ≤ 1)
    (hp : 1 ≤ p) (hd : 0 < d) (hT : 0 ≤ T) (hL : d*T ≤ L)
    (hL4 : 4 ≤ L) (hr : 16*(2+p/d) ≤ (2:ℝ)*k)
    (hC : 16*(2+(p-1)/d) ≤ C)
    (hbB : (b : ℝ) ≤ 2*(k:ℝ)*h/C)
    (hMx : (M:ℝ)*x ≤ 2*(k:ℝ)*h/C)
    (hxlog : -Real.log x ≤ (p-1)*T+L)
    (hrow : (M:ℝ)/h ≤ Real.exp (p*T+L))
    (hhit : u/k ≤ 2*Real.exp (-L)) :
    (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) *
      ((Nat.choose M h : ℝ) * (Real.exp 1*u/k)^(k*h)) ≤
      Real.exp (-(2*(k:ℝ)*h*L/8)) := by
  have hC0 : 0 < C := by
    have : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd.le
    linarith
  let B : ℝ := 2*(k:ℝ)*h/C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htarget : (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) ≤
      Real.exp (B*(1+(p-1)*T+L)) := by
    apply (truncated_binomial_real M b hb x B hx hx1 hbB hMx).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  have hrow' : (Nat.choose M h : ℝ) ≤ Real.exp ((h:ℝ)*(1+p*T+L)) := by
    apply (RosBinom.choose_le M h hM hh).trans
    have he : Real.exp 1 * (M:ℝ) / h ≤ Real.exp (1+p*T+L) := by
      rw [show 1+p*T+L = 1+(p*T+L) by ring, Real.exp_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le
    exact (pow_le_pow_left₀ (by positivity) he h).trans_eq (Real.exp_nat_mul _ _).symm
  have hhit' : (Real.exp 1*u/k)^(k*h) ≤
      Real.exp ((k:ℝ)*h*(1+Real.log 2-L)) := by
    have he : Real.exp 1*u/k ≤ Real.exp (1+Real.log 2-L) := by
      rw [show 1+Real.log 2-L = 1+(Real.log 2+(-L)) by ring, Real.exp_add,
        Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hhit (Real.exp_pos _).le
    have he' := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp 1*u/k) he (k*h)
    rw [← Real.exp_nat_mul, Nat.cast_mul] at he'
    exact he'
  calc
    _ ≤ Real.exp (B*(1+(p-1)*T+L)) *
        (Real.exp ((h:ℝ)*(1+p*T+L)) * Real.exp ((k:ℝ)*h*(1+Real.log 2-L))) := by
      apply mul_le_mul htarget
      · exact mul_le_mul hrow' hhit' (by positivity) (by positivity)
      · positivity
      · positivity
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn := incidence_log_decay p d T L (2*(k:ℝ)) h C hp hd hT hL hL4 hr (Nat.cast_nonneg _) hC
      dsimp [B]
      linarith

#print axioms incidence_numeric_decay
end RosWeighted
