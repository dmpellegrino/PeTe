import APSS_GaussianBandSum

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A bounded increasing potential for the dyadic sum. It avoids a separate
split into the small-scale and large-scale geometric tails. -/
def dyadicPotential (s : ℝ) : ℝ := Real.sqrt s/(1+Real.sqrt s)

theorem dyadicPotential_bounds (s : ℝ) : 0 ≤ dyadicPotential s ∧ dyadicPotential s ≤ 1 := by
  unfold dyadicPotential
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 1+Real.sqrt s)).mpr (by linarith)⟩

/-- A difference of bounded potentials dominates the decaying dyadic term. -/
theorem dyadic_decay_telescopes {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt s * Real.exp (-s/2) ≤
      16*(dyadicPotential (2*s)-dyadicPotential s) := by
  let r := Real.sqrt s
  let a := Real.sqrt 2
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = s := Real.sq_sqrt hs
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_lo : 11/8 ≤ a := by nlinarith
  have ha_hi : a ≤ 3/2 := by nlinarith
  have he : Real.exp (-s/2) ≤ 1/(1+s/2) := by
    rw [show -s/2 = -(s/2) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (s/2)])
  have h1 : r/(1+s/2) ≤ 4*r/(1+r)^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hr (sq_nonneg (r-1)),mul_nonneg hr hs]
  have h2 : r/(1+r)^2 ≤
      4*((a*r)/(1+a*r)-r/(1+r)) := by
    have hden : 0 < (1+a*r)*(1+r) := by positivity
    have hdiff : (a*r)/(1+a*r)-r/(1+r) =
        (a-1)*r/((1+a*r)*(1+r)) := by
      field_simp
      <;> ring
    rw [hdiff,← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    have hleft : 1+a*r ≤ (3/2)*(1+r) := by nlinarith [mul_le_mul_of_nonneg_right ha_hi hr]
    have hright : (3/2:ℝ) ≤ 4*(a-1) := by linarith
    calc
      _ = (1+a*r)*(r*(1+r)) := by ring
      _ ≤ ((3/2)*(1+r))*(r*(1+r)) := mul_le_mul_of_nonneg_right hleft (by positivity)
      _ = (3/2)*(r*(1+r)^2) := by ring
      _ ≤ (4*(a-1))*(r*(1+r)^2) := mul_le_mul_of_nonneg_right hright (by positivity)
      _ = _ := by ring
  have H : Real.sqrt (2*s) = a*r := Real.sqrt_mul (by norm_num) s
  unfold dyadicPotential
  rw [H]
  change r * Real.exp (-s/2) ≤ 16*((a*r)/(1+a*r)-r/(1+r))
  calc
    _ ≤ r * (1/(1+s/2)) := mul_le_mul_of_nonneg_left he hr
    _ = r/(1+s/2) := by ring
    _ ≤ 4*(r/(1+r)^2) := by simpa only [mul_div_assoc] using h1
    _ ≤ _ := by linarith

/-- Uniform dyadic sum for an arbitrary initial positive scale and any finite
number of bands. -/
theorem dyadic_decay_sum {s : ℝ} (hs : 0 ≤ s) (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.sqrt ((2:ℝ)^j*s) * Real.exp (-((2:ℝ)^j*s)/2) ≤ 16 := by
  let g := fun j : ℕ => dyadicPotential ((2:ℝ)^j*s)
  have H (j : ℕ) : Real.sqrt ((2:ℝ)^j*s) * Real.exp (-((2:ℝ)^j*s)/2) ≤
      16*(g (j+1)-g j) := by
    have h := dyadic_decay_telescopes (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^j) hs)
    simpa only [g,pow_succ,show (2:ℝ)^j*2*s = 2*((2:ℝ)^j*s) by ring] using h
  calc
    _ ≤ ∑ j ∈ Finset.range J, 16*(g (j+1)-g j) := Finset.sum_le_sum fun j _ => H j
    _ = 16*(g J-g 0) := by
      rw [← Finset.mul_sum]
      simp_rw [← neg_sub (g _) (g (_+1))]
      rw [Finset.sum_neg_distrib, Finset.sum_range_sub',neg_sub]
    _ ≤ 16 := by
      have hJ := (dyadicPotential_bounds ((2:ℝ)^J*s)).2
      have h0 := (dyadicPotential_bounds ((2:ℝ)^0*s)).1
      dsimp [g]
      linarith

/-- The exact decaying sum occurring in the manuscript, with an absolute
constant (not optimized) and the required theta^{-1/2} dependence. -/
theorem bandScale_decay_sum {L θ : ℝ} (hL : 1 < L) (hθ : 0 < θ) (J : ℕ) :
    ∑ j ∈ Finset.range J, Real.sqrt (bandScale L j) *
      Real.exp (-θ*bandScale L j/2) ≤ 16/Real.sqrt θ := by
  let s := θ*Real.log L/2
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hθ.le (Real.log_pos hL).le) (by norm_num)
  have hθs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have he (j : ℕ) : (2:ℝ)^j*s = θ*bandScale L j := by dsimp [s,bandScale]; ring
  have H := dyadic_decay_sum hs J
  simp_rw [he,Real.sqrt_mul hθ.le,show -(θ*bandScale L _)/2 = -θ*bandScale L _/2 by ring] at H
  apply (le_div_iff₀ hθs).mpr
  rw [mul_comm,Finset.mul_sum]
  simpa only [mul_assoc] using H

/-- Logarithmic upper bound by a square root, used in counting the bands. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2*Real.sqrt x := by
  have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at H
  linarith

/-- Choose a finite dyadic cutoff with the required lower bound and an
absolute upper bound on the number of bands. -/
theorem exists_dyadic_cutoff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ J : ℕ, 4/θ ≤ (2:ℝ)^J ∧ (J:ℝ) ≤ 16/Real.sqrt θ := by
  let a := Real.log (4/θ)/Real.log 2
  let J := ⌈a⌉₊
  have hlog2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have harg : 1 ≤ 4/θ := (le_div_iff₀ hθ).mpr (by linarith)
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg harg) (by linarith)
  have hJ : a ≤ (J:ℝ) := Nat.le_ceil _
  have hJ' : (J:ℝ) < a+1 := Nat.ceil_lt_add_one ha
  refine ⟨J,?_,?_⟩
  · have H := (div_le_iff₀ (by linarith : 0 < Real.log 2)).mp hJ
    have H' := Real.exp_le_exp.mpr H
    rw [Real.exp_log (by positivity),Real.exp_nat_mul,Real.exp_log (by norm_num)] at H'
    exact H'
  · have hroot : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    have hroot1 : Real.sqrt θ ≤ 1 := by simpa using Real.sqrt_le_sqrt hθ1
    have H := log_le_two_sqrt (by positivity : 0 < 4/θ)
    rw [Real.sqrt_div (by norm_num : 0 ≤ (4:ℝ)),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]] at H
    have ha' : a ≤ 8/Real.sqrt θ := by
      dsimp [a]
      apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
      have hh : 4/Real.sqrt θ ≤ 8/Real.sqrt θ*Real.log 2 := by
        field_simp
        linarith
      exact (show Real.log (4/θ) ≤ 4/Real.sqrt θ from by convert H using 1 <;> ring).trans hh
    apply (le_div_iff₀ hroot).mpr
    have hb := (le_div_iff₀ hroot).mp ha'
    nlinarith [mul_le_mul_of_nonneg_right hJ'.le hroot.le]

/-- The final theta power is absorbed by an absolute constant as in the
manuscript, using theta*log(1/theta) ≤ 1 (a slightly coarser bound). -/
theorem theta_power_bound {θ q : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hq : 1 ≤ q) (hrel : θ = 1-q/2) :
    θ^(-1/2-1/q) ≤ Real.exp 1 / θ := by
  have hq0 : 0 < q := by linarith
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1/θ)
  rw [one_div,Real.log_inv] at hlog
  have hθlog : θ*(-Real.log θ) ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hlog hθ.le
    rw [mul_sub,mul_inv_cancel₀ hθ.ne',mul_one] at H
    linarith
  have hlogneg : 0 ≤ -Real.log θ := neg_nonneg.mpr (Real.log_nonpos hθ.le hθ1)
  have hterm : θ/q*(-Real.log θ) ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hq0).mpr (by simpa only [one_mul] using hθlog.trans hq)
  have hrel' : -1/2-1/q = -1-θ/q := by rw [hrel]; field_simp <;> ring
  rw [hrel',Real.rpow_sub hθ,Real.rpow_neg hθ.le,Real.rpow_one]
  have hpos : 0 < θ^(θ/q) := Real.rpow_pos_of_pos hθ _
  have hx : (θ^(θ/q))⁻¹ ≤ Real.exp 1 := by
    rw [← Real.rpow_neg hθ.le,Real.rpow_def_of_pos hθ]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    θ⁻¹ / θ^(θ/q) = (θ^(θ/q))⁻¹ / θ := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hx hθ.le

#print axioms dyadicPotential_bounds
#print axioms dyadic_decay_telescopes
#print axioms dyadic_decay_sum
#print axioms bandScale_decay_sum
#print axioms log_le_two_sqrt
#print axioms exists_dyadic_cutoff
#print axioms theta_power_bound
end
end APSS
