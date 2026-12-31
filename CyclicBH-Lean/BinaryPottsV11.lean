import HypercontractiveV11
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace CyclicBH
open Finset Set

lemma binaryNegativePowerSum (p t : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    (2:ℝ) ≤ (1+t)^(p-2) + (1-t)^(p-2) := by
  let a := (1+t)^(2-p)
  let b := (1-t)^(2-p)
  have ha : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have h1 : a ≤ 1+(2-p)*t :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have h2 : b ≤ 1-(2-p)*t := by
    have H := rpow_one_add_le_one_add_mul_self (s := -t) (p := 2-p)
      (by linarith) (by linarith) (by linarith)
    simpa [b, sub_eq_add_neg, mul_neg] using H
  have hs : a+b ≤ 2 := by linarith
  have hpw := mul_le_mul_of_nonneg_right hs (show 0 ≤ a+b by positivity)
  have hab : 2*a*b ≤ a+b := by nlinarith [sq_nonneg (a-b)]
  rw [show p-2 = -(2-p) by ring, Real.rpow_neg (by linarith : 0 ≤ 1+t),
    Real.rpow_neg (by linarith : 0 ≤ 1-t)]
  change 2 ≤ a⁻¹ + b⁻¹
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  calc
    a*b*2 ≤ a+b := by linarith
    _ = a*b*(a⁻¹+b⁻¹) := by field_simp; ring

/-- Binary Bernoulli inequality with the exact p(p−1) quadratic term. -/
theorem binaryPowerQuadratic (p t : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    2+p*(p-1)*t^2 ≤ (1+t)^p+(1-t)^p := by
  let F (x : ℝ) := (1+x)^p+(1-x)^p-2-p*(p-1)*x^2
  let D (x : ℝ) := p*((1+x)^(p-1)-(1-x)^(p-1))-2*p*(p-1)*x
  have hcplus : Continuous (fun x : ℝ => 1+x) := continuous_const.add continuous_id
  have hcminus : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  have hpowplus (r : ℝ) (hr : 0 ≤ r) : Continuous (fun x : ℝ => (1+x)^r) :=
    hcplus.rpow_const fun _ => Or.inr hr
  have hpowminus (r : ℝ) (hr : 0 ≤ r) : Continuous (fun x : ℝ => (1-x)^r) :=
    hcminus.rpow_const fun _ => Or.inr hr
  have hFc : Continuous F := by
    unfold F
    exact (((hpowplus p (by linarith)).add (hpowminus p (by linarith))).sub
      continuous_const).sub (continuous_const.mul (continuous_id.pow 2))
  have hDc : Continuous D := by
    unfold D
    exact (continuous_const.mul ((hpowplus (p-1) (by linarith)).sub
      (hpowminus (p-1) (by linarith)))).sub (continuous_const.mul continuous_id)
  have hplus (x : ℝ) : HasDerivAt (fun t => 1+t) 1 x := by
    exact (hasDerivAt_id' x).const_add 1
  have hminus (x : ℝ) : HasDerivAt (fun t => 1-t) (-1) x := by
    exact (hasDerivAt_id' x).const_sub 1
  have hD (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt D (p*(p-1)*((1+x)^(p-2)+(1-x)^(p-2)-2)) x := by
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1 := (hplus x).rpow_const (p := p-1) (Or.inl (by linarith))
    have h2 := (hminus x).rpow_const (p := p-1) (Or.inl (by linarith))
    have h := ((h1.fun_sub h2).const_mul p).fun_sub ((hasDerivAt_id' x).const_mul (2*p*(p-1)))
    exact h.congr_deriv (by rw [show p-1-1 = p-2 by ring]; ring)
  have hF (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt F (D x) x := by
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1 := (hplus x).rpow_const (p := p) (Or.inl (by linarith))
    have h2 := (hminus x).rpow_const (p := p) (Or.inl (by linarith))
    have h := ((h1.fun_add h2).sub_const (2:ℝ)).fun_sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul (p*(p-1)))
    exact h.congr_deriv (by unfold D; norm_num; ring)
  have hmD : MonotoneOn D (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hDc.continuousOn
      (f' := fun x => p*(p-1)*((1+x)^(p-2)+(1-x)^(p-2)-2))
    · intro x hx
      rw [interior_Icc] at hx
      exact (hD x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have H := binaryNegativePowerSum p x hp hp2 hx.1.le hx.2
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hD0 : D 0 = 0 := by simp [D]
  have hmF : MonotoneOn F (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hFc.continuousOn (f' := D)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have H := hmD (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num) ⟨hx.1.le,hx.2.le⟩ hx.1.le
      rwa [hD0] at H
  have h := hmF (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num) ⟨ht,ht1⟩ ht
  have hF0 : F 0 = 0 := by norm_num [F]
  rw [hF0] at h
  unfold F at h
  linarith

/-- The sharp two-point inequality behind the binary noise operator. -/
theorem binarySharpScalar (p t : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1+(p-1)*t^2 ≤ (((1+t)^p+(1-t)^p)/2)^(2/p) := by
  have h1 : (1+(p-1)*t^2)^(p/2) ≤ 1+(p/2)*((p-1)*t^2) :=
    rpow_one_add_le_one_add_mul_self (by nlinarith [sq_nonneg t])
      (by linarith) (by linarith)
  have h2 := binaryPowerQuadratic p t hp hp2 ht ht1
  have h3 : (1+(p-1)*t^2)^(p/2) ≤ ((1+t)^p+(1-t)^p)/2 := by linarith
  have hbase : 0 ≤ 1+(p-1)*t^2 := by positivity
  have H := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h3 (by positivity : 0 ≤ 2/p)
  rw [← Real.rpow_mul hbase, show p/2*(2/p) = (1:ℝ) by field_simp, Real.rpow_one] at H
  exact H

theorem binaryScalarMean (p a b : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a+b)/2)^2 + (p-1)*((a-b)/2)^2 ≤ ((a^p+b^p)/2)^(2/p) := by
  wlog hab : b ≤ a generalizing a b
  · have H := this b a hb ha (le_of_not_ge hab)
    convert H using 1 <;> ring
  by_cases hzero : a+b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha',hb', Real.zero_rpow (by linarith : p ≠ 0),
      Real.zero_rpow (by positivity : (2/p:ℝ) ≠ 0)]
  · let M := (a+b)/2
    let T := (a-b)/(a+b)
    have hM : 0 < M := by unfold M; apply div_pos (lt_of_le_of_ne (by positivity) (Ne.symm hzero)); norm_num
    have hsum : 0 < a+b := by unfold M at hM; linarith
    have hT : 0 ≤ T := by unfold T; exact div_nonneg (sub_nonneg.mpr hab) hsum.le
    have hT1 : T ≤ 1 := by unfold T; apply (div_le_iff₀ hsum).2; linarith
    have ha' : a = M*(1+T) := by unfold M T; field_simp; ring
    have hb' : b = M*(1-T) := by unfold M T; field_simp; ring
    have hsum' : (a^p+b^p)/2 = M^p * (((1+T)^p+(1-T)^p)/2) := by
      rw [ha',hb',Real.mul_rpow hM.le (by linarith : 0 ≤ 1+T),
        Real.mul_rpow hM.le (by linarith : 0 ≤ 1-T)]
      ring
    have hL : ((a+b)/2)^2 + (p-1)*((a-b)/2)^2 =
        M^2*(1+(p-1)*T^2) := by unfold M T; field_simp
    have hR : ((a^p+b^p)/2)^(2/p) =
        M^2*(((1+T)^p+(1-T)^p)/2)^(2/p) := by
      have hnn : 0 ≤ ((1+T)^p+(1-T)^p)/2 :=
        div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_nonneg (by linarith) _)) (by norm_num)
      rw [hsum',Real.mul_rpow (Real.rpow_nonneg hM.le _) hnn,
        ← Real.rpow_mul hM.le,show p*(2/p)=(2:ℝ) by field_simp,Real.rpow_two]
    rw [hL,hR]
    exact mul_le_mul_of_nonneg_left (binarySharpScalar p T hp hp2 hT hT1) (sq_nonneg M)

lemma sum_zmod_two (f : ZMod 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]
  rfl

/-- Binary single-coordinate hypercontractivity at the sharp noise. -/
theorem binarySingleSiteHC (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    FiniteKernelHC (pottsKernel 2 (Real.sqrt (p-1))) p ((2:ℝ)^(1-2/p)) := by
  intro g hg
  let ρ := Real.sqrt (p-1)
  have hρ : ρ^2 = p-1 := Real.sq_sqrt (by linarith)
  have H := binaryScalarMean p (g 0) (g 1) hp hp2 (hg 0) (hg 1)
  have hL : (∑ x, (∑ y, pottsKernel 2 ρ x y * g y)^2) =
      2*(((g 0+g 1)/2)^2 + (p-1)*((g 0-g 1)/2)^2) := by
    rw [sum_zmod_two, sum_zmod_two, sum_zmod_two]
    simp [pottsKernel, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
    linear_combination (g 0-g 1)^2 / 2 * hρ
  have hR : (2:ℝ)^(1-2/p) * (∑ y, (g y)^p)^(2/p) =
      2*(((g 0)^p+(g 1)^p)/2)^(2/p) := by
    have hnn : 0 ≤ (g 0)^p+(g 1)^p := add_nonneg (Real.rpow_nonneg (hg 0) _)
      (Real.rpow_nonneg (hg 1) _)
    rw [sum_zmod_two, Real.div_rpow hnn (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_one]
    ring
  change (∑ x, (∑ y, pottsKernel 2 ρ x y * g y)^2) ≤ _
  rw [hL,hR]
  exact mul_le_mul_of_nonneg_left H (by norm_num)

/-- Proposition 3.1 at q=2, with no external hypercontractivity hypothesis. -/
theorem binaryPottsHC (n : ℕ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    RealPottsHC 2 n p ((p-1)^(gammaPotts 2)) := by
  have hh : (p-1)^(gammaPotts 2) = Real.sqrt (p-1) := by
    norm_num [gammaPotts, Real.sqrt_eq_rpow]
  rw [hh]
  apply pottsHC_tensorize 2 p _ hp.le hp2 (Real.sqrt_nonneg _)
    (Real.sqrt_le_one.mpr (by linarith))
  exact binarySingleSiteHC p hp hp2

end CyclicBH
#print axioms CyclicBH.binaryNegativePowerSum
#print axioms CyclicBH.binaryPowerQuadratic
#print axioms CyclicBH.binarySharpScalar

#print axioms CyclicBH.binaryScalarMean
#print axioms CyclicBH.sum_zmod_two
#print axioms CyclicBH.binarySingleSiteHC
#print axioms CyclicBH.binaryPottsHC
