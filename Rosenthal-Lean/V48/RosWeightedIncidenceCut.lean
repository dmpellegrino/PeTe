import RosWeightedUniformHits
open Finset
namespace RosWeighted

noncomputable def incidenceU (M k h : ℕ) (p d C : ℝ) : ℝ :=
  min ((2*(k:ℝ))^(1-d)) ((h:ℝ)*(2*(k:ℝ))^(p+1)/(C*M))

/-- Substitute the exact cutoff and density choices from the V48 proof
into the previously certified numerical estimate. -/
theorem incidence_cut_decay (M b k h : ℕ) (hb : b ≤ M)
    (hM : 0 < M) (hh : 0 < h) (hk : 0 < k) (p d C : ℝ)
    (hp : 2 < p) (hd : 0 < d) (hd1 : d < 1)
    (hr : 16*(2+p/d) ≤ (2:ℝ)*k)
    (hC : 16*(2+(p-1)/d) ≤ C)
    (hlog : 4 ≤ d*Real.log (2*(k:ℝ)))
    (hbB : (b : ℝ) ≤ 2*(k:ℝ)*h/C) :
    (∑ a ∈ range (b+1), (Nat.choose M a : ℝ)) *
      ((Nat.choose M h : ℝ) * (Real.exp 1*incidenceU M k h p d C/k)^(k*h)) ≤
      Real.exp (-(d/8)*(2*(k:ℝ))*h*Real.log (2*(k:ℝ))) := by
  let r : ℝ := 2*(k:ℝ)
  let u := incidenceU M k h p d C
  let T := Real.log r
  let L := Real.log (r/u)
  let x := u/r^p
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hC0 : 0 < C := by
    have : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd.le
    linarith
  have hu0 : 0 < u := by
    dsimp [u, incidenceU, r]
    exact lt_min (by positivity) (by positivity)
  have hu1 : u ≤ r^(1-d) := min_le_left _ _
  have hu2 : u ≤ (h:ℝ)*r^(p+1)/(C*M) := min_le_right _ _
  have hT : 0 ≤ T := Real.log_nonneg hr1
  have hL_eq : L = T-Real.log u := Real.log_div hr0.ne' hu0.ne'
  have hL : d*T ≤ L := by
    have h := Real.log_le_log hu0 hu1
    rw [Real.log_rpow hr0] at h
    dsimp [T] at *
    rw [hL_eq]
    nlinarith
  have hL4 : 4 ≤ L := hlog.trans hL
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hxlog : Real.log x = Real.log u-p*T := by
    dsimp [x,T]
    rw [Real.log_div hu0.ne' (Real.rpow_pos_of_pos hr0 _).ne', Real.log_rpow hr0]
  have hx1 : x ≤ 1 := by
    have hlx : Real.log x ≤ 0 := by
      rw [hxlog]
      rw [hL_eq] at hL
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ p by linarith)) hT, mul_nonneg hd.le hT]
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlx
      _ = 1 := Real.exp_zero
  have hxlog' : -Real.log x ≤ (p-1)*T+L := by rw [hxlog,hL_eq]; ring_nf; rfl
  have hMx : (M:ℝ)*x ≤ r*h/C := by
    have hrp : 0 < r^p := Real.rpow_pos_of_pos hr0 _
    have hCM : 0 < C*(M:ℝ) := by positivity
    have he : r^(p+1) = r^p*r := by rw [Real.rpow_add hr0,Real.rpow_one]
    have hu' := (le_div_iff₀ hCM).mp hu2
    rw [he] at hu'
    dsimp [x]
    apply (le_div_iff₀ hC0).2
    apply (le_of_mul_le_mul_right _ hrp)
    calc
      _ = u*(C*M) := by field_simp; ring
      _ ≤ _ := hu'
      _ = _ := by ring
  have hrow : (M:ℝ)/h ≤ Real.exp (p*T+L) := by
    have he : Real.exp (p*T+L) = r^(p+1)/u := by
      rw [hL_eq, show p*T+(T-Real.log u) = (p+1)*T-Real.log u by ring,
        Real.exp_sub, Real.exp_log hu0, Real.rpow_def_of_pos hr0]
      congr 2
      exact mul_comm _ _
    rw [he]
    have hh0 : (0:ℝ)<h := by positivity
    have hCM : 0 < C*(M:ℝ) := by positivity
    have hu' := (le_div_iff₀ hCM).mp hu2
    have huM : u*(M:ℝ) ≤ h*r^(p+1) := by
      have hC1 : 1 ≤ C := by
        have : 0 ≤ (p-1)/d := div_nonneg (by linarith) hd.le
        linarith
      calc
        _ ≤ C*(u*M) := le_mul_of_one_le_left (by positivity) hC1
        _ = u*(C*M) := by ring
        _ ≤ _ := hu'
    apply (le_div_iff₀ hu0).2
    apply (le_of_mul_le_mul_right _ hh0)
    calc
      _ = u*M := by field_simp; ring
      _ ≤ _ := huM
      _ = _ := by ring
  have hhit : u/k ≤ 2*Real.exp (-L) := by
    have he : Real.exp (-L) = u/r := by
      rw [hL_eq, neg_sub, Real.exp_sub, Real.exp_log hu0]
      dsimp [T]
      rw [Real.exp_log hr0]
    rw [he]
    dsimp [r]
    exact le_of_eq (by field_simp [Nat.cast_ne_zero.mpr hk.ne'] <;> ring)
  have hn := incidence_numeric_decay M b k h hb hM hh hk u x p d T L C
    hu0.le hx0 hx1 (by linarith) hd hT hL hL4 hr hC hbB hMx hxlog' hrow hhit
  refine hn.trans ?_
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ r*h/8 by positivity)
  dsimp [r,T] at *
  nlinarith only [hm]

#print axioms incidence_cut_decay
end RosWeighted
