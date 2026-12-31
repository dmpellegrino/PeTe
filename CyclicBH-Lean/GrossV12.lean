import GrossChainV12
import PottsVarianceV11
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace CyclicBH
open Finset Set

noncomputable def uniformCovariance (q : ℕ) [NeZero q] (f g : ZMod q → ℝ) : ℝ :=
  uniformMean q (fun x => f x*g x) - uniformMean q f * uniformMean q g

noncomputable def uniformEntropy (q : ℕ) [NeZero q] (f : ZMod q → ℝ) : ℝ :=
  uniformMean q (fun x => f x*Real.log (f x)) -
    uniformMean q f * Real.log (uniformMean q f)

/-- Positive one-site sharp LSI. For rho(t)=exp(-t) its constant is 4γ. -/
def PositivePottsLSI (q : ℕ) [NeZero q] (γ : ℝ) : Prop :=
  ∀ f : ZMod q → ℝ, (∀ x, 0 < f x) →
    uniformEntropy q (fun x => (f x)^2) ≤ 4*γ*uniformVariance q f

lemma uniformCovariance_pairwise (q : ℕ) [NeZero q] (f g : ZMod q → ℝ) :
    (∑ x, ∑ y, (f x-f y)*(g x-g y))/(2*(q:ℝ)^2) =
      uniformCovariance q f g := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have H : (∑ x, ∑ y, (f x-f y)*(g x-g y)) =
      2*(q:ℝ)*(∑ x, f x*g x)-2*(∑ x, f x)*(∑ y,g y) := by
    calc
      _ = ∑ x, ∑ y, (f x*g x-f x*g y-f y*g x+f y*g y) := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := by
        simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ZMod.card, nsmul_eq_mul]
        ring
  rw [H]
  unfold uniformCovariance uniformMean
  field_simp

lemma uniformCovariance_self (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    uniformCovariance q g g = uniformVariance q g := by
  unfold uniformCovariance uniformVariance
  simp_rw [pow_two]

theorem grossChainCovariance (q : ℕ) [NeZero q] (r : ℝ) (hr : 1 < r) (hr2 : r ≤ 2)
    (u : ZMod q → ℝ) (hu : ∀ x, 0 < u x) :
    (4*(r-1)/r^2)*uniformVariance q (fun x => (u x)^(r/2)) ≤
      uniformCovariance q (fun x => (u x)^(r-1)) u := by
  rw [← uniformCovariance_self, ← uniformCovariance_pairwise, ← uniformCovariance_pairwise]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [← pow_two]
  exact grossChainScalar r (u x) (u y) hr hr2 (hu x) (hu y)

lemma uniformMean_pos (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, 0 < g x) :
    0 < uniformMean q g := by
  unfold uniformMean
  exact div_pos (sum_pos (fun x _ => hg x) univ_nonempty) (by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))

/-- Gross differentiation and monotonicity for strictly positive inputs on one site.
This proves the analytic implication from LSI without invoking Gross as an axiom. -/
theorem grossPositiveHC (q : ℕ) [NeZero q] (γ : ℝ) (hγ : 0 < γ)
    (hLSI : PositivePottsLSI q γ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (g : ZMod q → ℝ) (hg : ∀ x, 0 < g x) :
    (uniformMean q (fun x => (∑ y, pottsKernel q ((p-1)^γ) x y * g y)^2)) ≤
      (uniformMean q (fun x => (g x)^p))^(2/p) := by
  let M := uniformMean q g
  let T := γ * Real.log (1/(p-1))
  let u (t : ℝ) (x : ZMod q) := Real.exp (-t)*g x+(1-Real.exp (-t))*M
  let r (t : ℝ) := 1+(p-1)*Real.exp (t/γ)
  let A (t : ℝ) := uniformMean q (fun x => (u t x)^(r t))
  let F (t : ℝ) := Real.log (A t)/(r t)
  have hM : 0 < M := uniformMean_pos q g hg
  have hp1 : 0 < p-1 := by linarith
  have hT : 0 ≤ T := mul_nonneg hγ.le (Real.log_nonneg ((one_le_div₀ hp1).2 (by linarith)))
  have hrpos (t : ℝ) : 1 < r t := by unfold r; linarith [mul_pos hp1 (Real.exp_pos (t/γ))]
  have huPos (t : ℝ) (ht : 0 ≤ t) (x : ZMod q) : 0 < u t x := by
    unfold u
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (hg x))
      (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hM.le)
  have hApos (t : ℝ) (ht : 0 ≤ t) : 0 < A t :=
    uniformMean_pos q _ fun x => Real.rpow_pos_of_pos (huPos t ht x) _
  have hr0 : r 0 = p := by simp [r]
  have hrT : r T = 2 := by
    have he : T/γ = Real.log (1/(p-1)) := by unfold T; field_simp
    rw [show r T = 1+(p-1)*Real.exp (T/γ) from rfl, he,
      Real.exp_log (by positivity : 0 < 1/(p-1))]
    field_simp
    ring
  have hrle (t : ℝ) (ht : t ≤ T) : r t ≤ 2 := by
    rw [← hrT]
    unfold r
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ht hγ.le)) hp1.le)
  have hmean (t : ℝ) : uniformMean q (u t) = M := by
    have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    unfold u M uniformMean
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have huder (t : ℝ) (x : ZMod q) :
      HasDerivAt (fun t => u t x) (M-u t x) t := by
    have he := ((hasDerivAt_id' t).neg).exp
    have h := (he.mul_const (g x)).fun_add
      (((hasDerivAt_const t (1:ℝ)).fun_sub he).mul_const M)
    exact h.congr_deriv (by unfold u; simp only [Pi.neg_apply]; ring)
  have hrder (t : ℝ) : HasDerivAt r ((r t-1)/γ) t := by
    have he := ((hasDerivAt_id' t).div_const γ).exp
    have h := (he.const_mul (p-1)).const_add 1
    exact h.congr_deriv (by unfold r; ring)
  let C (t : ℝ) := uniformCovariance q (fun x => (u t x)^(r t-1)) (u t)
  let L (t : ℝ) := uniformMean q (fun x => (u t x)^(r t)*Real.log (u t x))
  have hAder (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt A (-(r t)*C t + ((r t-1)/γ)*L t) t := by
    have h := (HasDerivAt.fun_sum (u := univ) (fun x _ =>
      (huder t x).rpow (hrder t) (huPos t ht x))).div_const (q:ℝ)
    apply h.congr_deriv
    have he (x : ZMod q) : (M-u t x)*r t*(u t x)^(r t-1) +
          ((r t-1)/γ)*(u t x)^(r t)*Real.log (u t x) =
        -(r t)*((u t x)^(r t-1)*u t x) +
          r t*M*(u t x)^(r t-1) + ((r t-1)/γ)*((u t x)^(r t)*Real.log (u t x)) := by ring
    simp_rw [he,sum_add_distrib, ← mul_sum]
    unfold C L uniformCovariance
    rw [hmean]
    unfold uniformMean
    ring
  have hEntropy (t : ℝ) (ht : 0 ≤ t) :
      uniformEntropy q (fun x => (u t x)^(r t)) =
        r t*L t-A t*Real.log (A t) := by
    unfold uniformEntropy L A
    congr 1
    unfold uniformMean
    simp_rw [Real.log_rpow (huPos t ht _)]
    rw [← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    ring
  have hFder (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F
      ((((r t-1)/γ)*uniformEntropy q (fun x => (u t x)^(r t))-(r t)^2*C t) /
        ((r t)^2*A t)) t := by
    have hh := ((hAder t ht).log (hApos t ht).ne').div (hrder t)
      (by linarith [hrpos t] : r t ≠ 0)
    apply hh.congr_deriv
    rw [hEntropy t ht]
    field_simp [(hApos t ht).ne', hγ.ne', (show r t ≠ 0 by linarith [hrpos t])]
    ring
  have hFcont : ContinuousOn F (Set.Icc 0 T) := fun t ht =>
    (hFder t ht.1).continuousAt.continuousWithinAt
  have hFmono : AntitoneOn F (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hFcont
      (f' := fun t =>
        (((r t-1)/γ)*uniformEntropy q (fun x => (u t x)^(r t))-(r t)^2*C t) /
          ((r t)^2*A t))
    · intro t ht
      rw [interior_Icc] at ht
      exact (hFder t ht.1.le).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hLS := hLSI (fun x => (u t x)^(r t/2))
        (fun x => Real.rpow_pos_of_pos (huPos t ht.1.le x) _)
      have he : (fun x => ((u t x)^(r t/2))^2) = (fun x => (u t x)^(r t)) := by
        funext x
        rw [← Real.rpow_mul_natCast (huPos t ht.1.le x).le]
        congr 1
        push_cast
        ring
      rw [he] at hLS
      have hchain := grossChainCovariance q (r t) (hrpos t) (hrle t ht.2.le)
        (u t) (huPos t ht.1.le)
      change _ ≤ C t at hchain
      have h1 := mul_le_mul_of_nonneg_left hLS
        (show 0 ≤ (r t-1)/γ from div_nonneg (by linarith [hrpos t]) hγ.le)
      have h2 := mul_le_mul_of_nonneg_left hchain (sq_nonneg (r t))
      have hrne : r t ≠ 0 := by linarith [hrpos t]
      have hEq1 : (r t-1)/γ*(4*γ*uniformVariance q (fun x => (u t x)^(r t/2))) =
          4*(r t-1)*uniformVariance q (fun x => (u t x)^(r t/2)) := by field_simp
      have hEq2 : (r t)^2*((4*(r t-1)/(r t)^2)*
          uniformVariance q (fun x => (u t x)^(r t/2))) =
          4*(r t-1)*uniformVariance q (fun x => (u t x)^(r t/2)) := by field_simp
      rw [hEq1] at h1
      rw [hEq2] at h2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (sq_nonneg _) (hApos t ht.1.le).le)
  have hF := hFmono (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩)
    (show T ∈ Set.Icc 0 T from ⟨hT,le_rfl⟩) hT
  have huu : u 0 = g := by funext x; simp [u]
  have hρ : Real.exp (-T) = (p-1)^γ := by
    unfold T
    rw [Real.log_div one_ne_zero hp1.ne', Real.log_one, zero_sub, Real.rpow_def_of_pos hp1]
    congr 1
    ring
  have huT : u T = fun x => ∑ y, pottsKernel q ((p-1)^γ) x y * g y := by
    funext x
    rw [pottsSingleSite_apply]
    unfold u M
    rw [hρ]
  change Real.log (A T)/(r T) ≤ Real.log (A 0)/(r 0) at hF
  rw [hrT,hr0] at hF
  have hlog : Real.log (A T) ≤ Real.log (A 0)*(2/p) := by
    calc
      Real.log (A T) = 2*(Real.log (A T)/2) := by ring
      _ ≤ 2*(Real.log (A 0)/p) := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = _ := by ring
  have hh := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (hApos T hT), ← Real.rpow_def_of_pos (hApos 0 le_rfl)] at hh
  unfold A at hh
  rw [hrT,hr0,huT,huu] at hh
  simp_rw [Real.rpow_two] at hh
  exact hh

/-- The zero coordinates are permitted by continuous positive regularization. -/
theorem grossNonnegativeHC (q : ℕ) [NeZero q] (γ : ℝ) (hγ : 0 < γ)
    (hLSI : PositivePottsLSI q γ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (g : ZMod q → ℝ) (hg : ∀ x, 0 ≤ g x) :
    uniformMean q (fun x => (∑ y, pottsKernel q ((p-1)^γ) x y * g y)^2) ≤
      (uniformMean q (fun x => (g x)^p))^(2/p) := by
  let gN (n : ℕ) (x : ZMod q) := g x + 1/((n:ℝ)+1)
  have hp' : 0 < p := by linarith
  have hgN (n x) : 0 < gN n x := add_pos_of_nonneg_of_pos (hg x) (by positivity)
  have hlim (x : ZMod q) : Filter.Tendsto (fun n : ℕ => gN n x) Filter.atTop (nhds (g x)) := by
    have h := (tendsto_const_nhds (x := g x)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [gN] using h
  have hleft : Filter.Tendsto (fun n => uniformMean q (fun x =>
      (∑ y, pottsKernel q ((p-1)^γ) x y * gN n y)^2)) Filter.atTop
      (nhds (uniformMean q (fun x => (∑ y, pottsKernel q ((p-1)^γ) x y * g y)^2))) := by
    unfold uniformMean
    apply Filter.Tendsto.div_const
    apply tendsto_finsetSum
    intro x _
    apply Filter.Tendsto.pow
    exact tendsto_finsetSum _ (fun y _ => (hlim y).const_mul (pottsKernel q ((p-1)^γ) x y))
  have hright : Filter.Tendsto (fun n => (uniformMean q (fun x => (gN n x)^p))^(2/p))
      Filter.atTop (nhds ((uniformMean q (fun x => (g x)^p))^(2/p))) := by
    have hs : Filter.Tendsto (fun n => uniformMean q (fun x => (gN n x)^p)) Filter.atTop
        (nhds (uniformMean q (fun x => (g x)^p))) := by
      unfold uniformMean
      apply Filter.Tendsto.div_const
      exact tendsto_finsetSum _ (fun x _ => (hlim x).rpow_const (Or.inr hp'.le))
    exact hs.rpow_const (Or.inr (by positivity))
  exact le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall (fun n => grossPositiveHC q γ hγ hLSI p hp hp2 (gN n) (hgN n)))

/-- Gross's one-site implication in finite-kernel form. -/
theorem grossSingleSiteHC (q : ℕ) [NeZero q] (γ : ℝ) (hγ : 0 < γ)
    (hLSI : PositivePottsLSI q γ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    FiniteKernelHC (pottsKernel q ((p-1)^γ)) p ((q:ℝ)^(1-2/p)) := by
  apply (pottsSingleSiteHC_iff_variance q p _).2
  intro g hg
  rw [← pottsSingleSite_energy]
  exact grossNonnegativeHC q γ hγ hLSI p hp hp2 g hg

/-- Proposition 3.1 at its sharp parameter, for arbitrary dimensions.
Only the explicitly stated one-site log-Sobolev inequality remains an input. -/
theorem grossPottsHC_from_LSI (q n : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hLSI : PositivePottsLSI q (gammaPotts q)) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    RealPottsHC q n p ((p-1)^(gammaPotts q)) := by
  have hγ := gammaPotts_pos q hq
  have hb : 0 < p-1 := by linarith
  apply pottsHC_tensorize q p _ hp.le hp2 (Real.rpow_nonneg hb.le _)
    (Real.rpow_le_one hb.le (by linarith) hγ.le)
  exact grossSingleSiteHC q _ hγ hLSI p hp hp2

end CyclicBH
#print axioms CyclicBH.uniformCovariance_pairwise
#print axioms CyclicBH.grossChainCovariance
#print axioms CyclicBH.grossPositiveHC

#print axioms CyclicBH.grossNonnegativeHC
#print axioms CyclicBH.grossSingleSiteHC
#print axioms CyclicBH.grossPottsHC_from_LSI
