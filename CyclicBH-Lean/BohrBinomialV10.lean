import CyclicBH_V09
import Mathlib.Data.Nat.Choose.Bounds

namespace CyclicBH
open Filter Topology

/-- Elementary adjacent-log bounds, with no use of Stirling's formula. -/
theorem adjacentLogBounds (x : ℝ) (hx : 0 < x) :
    x * (Real.log (x+1) - Real.log x) ≤ 1 ∧
    1 ≤ (x+1) * (Real.log (x+1) - Real.log x) := by
  have hxp : 0 < x+1 := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hxp hx)
    rw [Real.log_div hxp.ne' hx.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hx.le
    calc
      _ ≤ x*((x+1)/x-1) := hh
      _ = _ := by field_simp; ring
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hxp)
    rw [Real.log_div hx.ne' hxp.ne'] at h
    have hh := mul_le_mul_of_nonneg_left h hxp.le
    have he : (x+1)*(x/(x+1)-1) = -1 := by field_simp; ring
    rw [he] at hh
    linarith

/-- Elementary bounds of integral accuracy for the logarithm of a factorial. -/
theorem factorialLogSandwich (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log n.factorial ∧
    Real.log n.factorial ≤ ((n : ℝ)+1) * Real.log n - n + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num
    · have hn' : 0 < n := Nat.pos_of_ne_zero h0
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn'
      obtain ⟨hlo,hhi⟩ := ih hn'
      obtain ⟨h1,h2⟩ := adjacentLogBounds (n : ℝ) hnr
      have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Real.log_mul (by positivity) hfac.ne']
      constructor
      · linarith
      · linarith

/-- Explicit finite remainder bound for (6.9), obtained from elementary
factorial bounds and monotonicity of the logarithm. -/
theorem binomialLogSandwich (n d : ℕ) (hd : 0 < d) (hdn : 2*d ≤ n) :
    0 ≤ Real.log ((n : ℝ)/d)+1 - Real.log (n.choose d)/d ∧
    Real.log ((n : ℝ)/d)+1 - Real.log (n.choose d)/d ≤
      2*(d : ℝ)/n + (1 + Real.log d)/d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hhalf : 2*(d : ℝ) ≤ n := by exact_mod_cast hdn
  have hfac : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hchoose : 0 < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ n)
  let b : ℝ := (n : ℝ)+1-d
  have hb : 0 < b := by unfold b; linarith
  have hbc : (↑(n+1-d) : ℝ) = b := by
    rw [Nat.cast_sub (by omega : d ≤ n+1), Nat.cast_add, Nat.cast_one]
  have hLo0 := (Nat.pow_le_choose (α := ℝ) d n)
  rw [hbc] at hLo0
  have hLo := Real.log_le_log (div_pos (pow_pos hb _) hfac) hLo0
  rw [Real.log_div (pow_ne_zero _ hb.ne') hfac.ne', Real.log_pow] at hLo
  have hHi := Real.log_le_log hchoose (Nat.choose_le_pow_div (α := ℝ) d n)
  rw [Real.log_div (pow_ne_zero _ hn'.ne') hfac.ne', Real.log_pow] at hHi
  obtain ⟨hfl,hfu⟩ := factorialLogSandwich d hd
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hb)
  rw [Real.log_div hn'.ne' hb.ne'] at hlog
  have hdiff : Real.log n - Real.log b ≤ 2*(d : ℝ)/n := by
    calc
      _ ≤ (n : ℝ)/b-1 := hlog
      _ = ((d : ℝ)-1)/b := by
        have he : (n : ℝ)-b = d-1 := by unfold b; ring
        rw [← he]
        field_simp
      _ ≤ (d : ℝ)/b := div_le_div_of_nonneg_right (by linarith) hb.le
      _ ≤ (d : ℝ)/((n : ℝ)/2) := div_le_div_of_nonneg_left hd'.le (by positivity) (by unfold b; linarith)
      _ = _ := by ring
  have hupper : Real.log (n.choose d) / (d : ℝ) ≤ Real.log n - Real.log d + 1 := by
    apply (div_le_iff₀ hd').2
    linarith
  have hlower : Real.log n - Real.log d + 1 -
      (2*(d : ℝ)/n + (1+Real.log d)/d) ≤ Real.log (n.choose d)/(d : ℝ) := by
    apply (le_div_iff₀ hd').2
    have hD := mul_le_mul_of_nonneg_left hdiff hd'.le
    have hE := div_mul_cancel₀ (1+Real.log (d : ℝ)) hd'.ne'
    nlinarith only [hLo,hfu,hD,hE]
  rw [Real.log_div hn'.ne' hd'.ne']
  exact ⟨by linarith, by linarith⟩


/-- Equation (6.9), jointly as d tends to infinity and d=o(n). -/
theorem binomialLogAsymptotic (d : ℕ → ℕ) (hd : Filter.Tendsto d Filter.atTop Filter.atTop)
    (hsmall : Filter.Tendsto (fun n : ℕ => (d n : ℝ) / n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => Real.log (n.choose (d n)) / d n -
      Real.log ((n : ℝ) / d n) - 1) Filter.atTop (nhds 0) := by
  have hdat : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hdn : ∀ᶠ n in atTop, 0 < d n ∧ 2*d n ≤ n := by
    filter_upwards [hd.eventually (eventually_gt_atTop (0:ℕ)), eventually_gt_atTop (0:ℕ),
      hsmall.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hdpos hnpos hfrac
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
    have h := (div_lt_iff₀ hn').1 hfrac
    refine ⟨hdpos, ?_⟩
    exact_mod_cast (by linarith : (2 : ℝ)*(d n : ℝ) ≤ n)
  have hlog : Tendsto (fun n : ℕ => Real.log (d n : ℝ) / d n) atTop (nhds 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hdat
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hdat
  have hlog1 : Tendsto (fun n : ℕ => (1 + Real.log (d n : ℝ))/d n) atTop (nhds 0) := by
    simpa only [add_div, add_zero] using hone.add hlog
  have hsmall2 : Tendsto (fun n : ℕ => 2*(d n : ℝ)/n) atTop (nhds 0) := by
    simpa only [← mul_div_assoc, mul_zero] using hsmall.const_mul 2
  have hLim : Tendsto (fun n : ℕ => 2*(d n : ℝ)/n + (1 + Real.log (d n : ℝ))/d n) atTop (nhds 0) := by
    simpa only [add_zero] using hsmall2.add hlog1
  have herr : Tendsto (fun n : ℕ => Real.log ((n : ℝ)/d n)+1 -
      Real.log (n.choose (d n))/d n) atTop (nhds 0) :=
    squeeze_zero'
      (hdn.mono fun n hn => (binomialLogSandwich n (d n) hn.1 hn.2).1)
      (hdn.mono fun n hn => (binomialLogSandwich n (d n) hn.1 hn.2).2)
      hLim
  have he := herr.neg
  rw [neg_zero] at he
  convert he using 1
  ext n
  ring


#print axioms CyclicBH.adjacentLogBounds
#print axioms CyclicBH.factorialLogSandwich
#print axioms CyclicBH.binomialLogSandwich
#print axioms CyclicBH.binomialLogAsymptotic
end CyclicBH
