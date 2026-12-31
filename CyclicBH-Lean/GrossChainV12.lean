import CyclicBH_V11
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace CyclicBH
open Set

/-- The sharp two-point chain inequality used in Gross's derivative argument.
The coefficient is the Stroock--Varopoulos constant. -/
theorem grossChainRatio (r t : ℝ) (hr : 1 < r) (hr2 : r ≤ 2) (ht : 1 ≤ t) :
    (4*(r-1)/r^2)*(t^(r/2)-1)^2 ≤ (t^(r-1)-1)*(t-1) := by
  let c := 4*(r-1)/r^2
  let F (x : ℝ) := (1-c)*(x^r+1)-x^(r-1)-x+2*c*x^(r/2)
  let D (x : ℝ) := (1-c)*r*x^(r-1)-(r-1)*x^(r-2)-1+c*r*x^(r/2-1)
  let DD (x : ℝ) := (1-c)*r*(r-1)*x^(r-2)-(r-1)*(r-2)*x^(r-3)+
    c*r*(r/2-1)*x^(r/2-2)
  have hr0 : 0 < r := by linarith
  have hct : ContinuousOn F (Set.Ici 1) := by
    unfold F
    exact (((continuousOn_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ r)).continuousOn.add
      continuousOn_const)).sub (Real.continuous_rpow_const (by linarith : 0 ≤ r-1)).continuousOn).sub
      continuousOn_id).add (continuousOn_const.mul
        (Real.continuous_rpow_const (by linarith : 0 ≤ r/2)).continuousOn)
  have hdct : ContinuousOn D (Set.Ici 1) := by
    unfold D
    have hp (s : ℝ) : ContinuousOn (fun x : ℝ => x^s) (Set.Ici 1) :=
      fun x hx => (Real.continuousAt_rpow_const x s (Or.inl (by linarith [show (1:ℝ) ≤ x from hx]))).continuousWithinAt
    exact (((continuousOn_const.mul (hp (r-1))).sub (continuousOn_const.mul (hp (r-2)))).sub
      continuousOn_const).add (continuousOn_const.mul (hp (r/2-1)))
  have hF (x : ℝ) (hx : 1 < x) : HasDerivAt F (D x) x := by
    have hx0 : 0 < x := by linarith
    have h₁ := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx0.ne')
    have h₂ := Real.hasDerivAt_rpow_const (x := x) (p := r-1) (Or.inl hx0.ne')
    have h₃ := Real.hasDerivAt_rpow_const (x := x) (p := r/2) (Or.inl hx0.ne')
    have H := (((h₁.add_const 1).const_mul (1-c)).fun_sub h₂).fun_sub (hasDerivAt_id' x)
    have H' := H.fun_add (h₃.const_mul (2*c))
    exact H'.congr_deriv (by unfold D; ring)
  have hD (x : ℝ) (hx : 1 < x) : HasDerivAt D (DD x) x := by
    have hx0 : 0 < x := by linarith
    have h₁ := Real.hasDerivAt_rpow_const (x := x) (p := r-1) (Or.inl hx0.ne')
    have h₂ := Real.hasDerivAt_rpow_const (x := x) (p := r-2) (Or.inl hx0.ne')
    have h₃ := Real.hasDerivAt_rpow_const (x := x) (p := r/2-1) (Or.inl hx0.ne')
    have H := (((h₁.const_mul ((1-c)*r)).fun_sub (h₂.const_mul (r-1))).sub_const 1).fun_add
      (h₃.const_mul (c*r))
    exact H.congr_deriv (by unfold DD; rw [show r-1-1=r-2 by ring,
      show r-2-1=r-3 by ring,show r/2-1-1=r/2-2 by ring]; ring)
  have hpDD (x : ℝ) (hx : 1 < x) : 0 ≤ DD x := by
    have hx0 : 0 < x := by linarith
    have hpow : x^(1-r/2) ≤ 1+(1-r/2)*(x-1) := by
      have H := rpow_one_add_le_one_add_mul_self (s := x-1) (p := 1-r/2)
        (by linarith) (by linarith) (by linarith)
      rwa [show 1+(x-1)=x by ring] at H
    have hbracket : 0 ≤ ((2-r)/r)*x+1-(2/r)*x^(1-r/2) := by
      have H := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2/r by positivity)
      have he : (2/r)*(1+(1-r/2)*(x-1)) = ((2-r)/r)*x+1 := by field_simp; ring
      rw [he] at H
      linarith
    have hfactor : DD x = (r-1)*(2-r)*x^(r-3)*(((2-r)/r)*x+1-(2/r)*x^(1-r/2)) := by
      unfold DD c
      have e1 : x^(r-2) = x^(r-3)*x := by
        calc
          x^(r-2) = x^(r-3+1) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
      have e2 : x^(r/2-2) = x^(r-3)*x^(1-r/2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [e1,e2]
      field_simp
      ring
    rw [hfactor]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg hx0.le _)) hbracket
  have hmonoD : MonotoneOn D (Set.Ici (1:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hdct (f' := DD)
    · intro x hx
      rw [interior_Ici] at hx
      exact (hD x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hpDD x hx
  have hD1 : D 1 = 0 := by simp [D]; ring
  have hmonoF : MonotoneOn F (Set.Ici (1:ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hct (f' := D)
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h := hmonoD (show (1:ℝ) ∈ Set.Ici 1 by exact Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Set.mem_Ioi.mp hx).le) (Set.mem_Ioi.mp hx).le
      rwa [hD1] at h
  have hF1 : F 1 = 0 := by simp [F]; ring
  have hnonneg := hmonoF (show (1:ℝ) ∈ Set.Ici 1 by exact Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hF1] at hnonneg
  have ht0 : 0 < t := by linarith
  have hpow1 : t^(r-1)*t = t^r := by
    calc
      t^(r-1)*t = t^(r-1)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = t^(r-1+1) := (Real.rpow_add ht0 _ _).symm
      _ = _ := by congr 1; ring
  have hpow2 : (t^(r/2))^2 = t^r := by
    rw [← Real.rpow_mul_natCast ht0.le]; congr 1; push_cast; ring
  unfold F at hnonneg
  change c*(t^(r/2)-1)^2 ≤ _
  have he : (t^(r-1)-1)*(t-1)-c*(t^(r/2)-1)^2 =
      (1-c)*(t^r+1)-t^(r-1)-t+2*c*t^(r/2) := by
    linear_combination hpow1 - c*hpow2
  linarith

/-- Homogeneous form for arbitrary positive inputs. -/
theorem grossChainScalar (r a b : ℝ) (hr : 1 < r) (hr2 : r ≤ 2)
    (ha : 0 < a) (hb : 0 < b) :
    (4*(r-1)/r^2)*(a^(r/2)-b^(r/2))^2 ≤ (a^(r-1)-b^(r-1))*(a-b) := by
  wlog hab : b ≤ a generalizing a b
  · have H := this b a hb ha (le_of_not_ge hab)
    convert H using 1 <;> ring
  let t := a/b
  have ht : 1 ≤ t := (one_le_div₀ hb).2 hab
  have ht0 : 0 < t := by linarith
  have he : a = b*t := by unfold t; field_simp
  have hp (s : ℝ) : a^s = b^s*t^s := by rw [he, Real.mul_rpow hb.le ht0.le]
  have hpow : (b^(r/2))^2 = b^r := by
    rw [← Real.rpow_mul_natCast hb.le]; congr 1; push_cast; ring
  have hpow' : b^(r-1)*b = b^r := by
    calc
      b^(r-1)*b = b^(r-1)*b^(1:ℝ) := by rw [Real.rpow_one]
      _ = b^(r-1+1) := (Real.rpow_add hb _ _).symm
      _ = _ := by congr 1; ring
  have hL : (a^(r/2)-b^(r/2))^2 = b^r*(t^(r/2)-1)^2 := by
    rw [hp, ← hpow]
    ring
  have hR : (a^(r-1)-b^(r-1))*(a-b) = b^r*((t^(r-1)-1)*(t-1)) := by
    rw [hp, he, ← hpow']
    ring
  rw [hL,hR,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (grossChainRatio r t hr hr2 ht) (Real.rpow_nonneg hb.le _)

end CyclicBH
#print axioms CyclicBH.grossChainRatio

#print axioms CyclicBH.grossChainScalar
