import PottsV10
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace CyclicBH
open Set

noncomputable def bernoulliLSConstant (r : ℝ) : ℝ :=
  if r = 1/2 then 2 else Real.log ((1-r)/r)/(1-2*r)

theorem logOdds_bounds (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    2*t ≤ Real.log ((1+t)/(1-t)) ∧
      Real.log ((1+t)/(1-t)) ≤ 2*t/(1-t^2) := by
  have hlo := Real.sum_range_le_log_div ht ht1 1
  have hhi := Real.log_div_le_sum_range_add ht ht1 0
  simp at hlo hhi
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

theorem logOdds_div_monotone :
    MonotoneOn (fun t : ℝ => Real.log ((1+t)/(1-t))/t) (Ioo 0 1) := by
  let L (t : ℝ) := Real.log ((1+t)/(1-t))
  have hL (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt L (2/(1-t^2)) t := by
    have hp : 0 < 1+t := by linarith [ht.1]
    have hm : 0 < 1-t := by linarith [ht.2]
    have hh := (((hasDerivAt_id' t).const_add 1).div
      ((hasDerivAt_id' t).const_sub 1) hm.ne').log (div_ne_zero hp.ne' hm.ne')
    have hh1 : 1-t^2 ≠ 0 := ne_of_gt (by nlinarith [mul_pos hp hm])
    exact hh.congr_deriv (by simp only [Pi.div_apply]; field_simp [hh1]; ring)
  have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => L t/t) ((2*t/(1-t^2)-L t)/t^2) t := by
    have h := (hL t ht).div (hasDerivAt_id' t) ht.1.ne'
    exact h.congr_deriv (by ring)
  change MonotoneOn (fun t => L t/t) (Ioo 0 1)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (f' := fun t => (2*t/(1-t^2)-L t)/t^2)
  · intro t ht
    exact (hD t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hi : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    exact div_nonneg (sub_nonneg.mpr (logOdds_bounds t hi.1.le hi.2).2) (sq_nonneg _)

theorem bernoulliLSConstant_antitone :
    AntitoneOn bernoulliLSConstant (Ioc 0 (1/2)) := by
  intro r hr s hs hrs
  have hr0 := hr.1
  have hs0 := hs.1
  have hr1 := hr.2
  have hs1 := hs.2
  have he (u : ℝ) (hu0 : 0 < u) (_hu1 : u ≤ 1/2) (hu : u ≠ 1/2) :
      bernoulliLSConstant u =
        Real.log ((1+(1-2*u))/(1-(1-2*u)))/(1-2*u) := by
    unfold bernoulliLSConstant
    rw [if_neg hu]
    congr 2
    field_simp
    ring
  by_cases hsEq : s = 1/2
  · rw [hsEq]
    by_cases hrEq : r = 1/2
    · rw [hrEq]
    · rw [he r hr0 hr1 hrEq, bernoulliLSConstant, if_pos rfl]
      have hrt : 0 < 1-2*r := by
        exact sub_pos.mpr (by linarith [lt_of_le_of_ne hr1 hrEq])
      apply (le_div_iff₀ hrt).mpr
      exact (logOdds_bounds _ hrt.le (by linarith)).1
  · have hrEq : r ≠ 1/2 := by intro he; apply hsEq; linarith
    rw [he r hr0 hr1 hrEq, he s hs0 hs1 hsEq]
    have hslt : s < 1/2 := lt_of_le_of_ne hs1 hsEq
    have hrlt : r < 1/2 := lt_of_le_of_ne hr1 hrEq
    exact logOdds_div_monotone
      (show 1-2*s ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show 1-2*r ∈ Ioo (0:ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)

theorem bernoulliLSConstant_uniform (q : ℕ) (hq : 2 ≤ q) :
    bernoulliLSConstant (1/(q:ℝ)) = 4*gammaPotts q := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  by_cases h : q = 2
  · subst q
    norm_num [bernoulliLSConstant, gammaPotts]
  · have hq3 : (2:ℝ) < q := by exact_mod_cast (show 2 < q by omega)
    have hn : (1/(q:ℝ)) ≠ 1/2 := by
      intro he
      have hEq := (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)).mp he
      linarith
    unfold bernoulliLSConstant gammaPotts
    rw [if_neg hn, if_neg h]
    have he : (1-1/(q:ℝ))/(1/(q:ℝ)) = (q:ℝ)-1 := by field_simp
    rw [he]
    field_simp

theorem bernoulliLSConstant_le_gamma (q : ℕ) (hq : 2 ≤ q) (r : ℝ)
    (hr : 1/(q:ℝ) ≤ r) (hr1 : r ≤ 1/2) :
    bernoulliLSConstant r ≤ 4*gammaPotts q := by
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ)/(q:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hq0).2
    linarith
  rw [← bernoulliLSConstant_uniform q hq]
  exact bernoulliLSConstant_antitone
    ⟨by positivity,hq1⟩ ⟨(by positivity : 0 < 1/(q:ℝ)).trans_le hr,hr1⟩ hr

/-- Reflection of a two-point probability law leaves its LS coefficient unchanged. -/
theorem bernoulliLSConstant_symm (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    bernoulliLSConstant (1-r) = bernoulliLSConstant r := by
  by_cases h : r = 1/2
  · subst r; norm_num [bernoulliLSConstant]
  · have h' : 1-r ≠ 1/2 := by intro he; apply h; linarith
    unfold bernoulliLSConstant
    rw [if_neg h, if_neg h']
    have he : (1-(1-r))/(1-r) = (((1-r)/r) : ℝ)⁻¹ := by rw [inv_div]; ring_nf
    rw [he, Real.log_inv, show 1-2*(1-r) = -(1-2*r) by ring, neg_div_neg_eq]

/-- A nontrivial split of a uniform q-point law has LS coefficient
bounded by that of a singleton split, regardless of ordering. -/
theorem bernoulliLSConstant_le_gamma_symm (q : ℕ) (hq : 2 ≤ q) (r : ℝ)
    (hr : 1/(q:ℝ) ≤ r) (hr1 : r ≤ 1-1/(q:ℝ)) :
    bernoulliLSConstant r ≤ 4*gammaPotts q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsmall : 0 < 1/(q:ℝ) := by positivity
  by_cases h : r ≤ 1/2
  · exact bernoulliLSConstant_le_gamma q hq r hr h
  · rw [← bernoulliLSConstant_symm r (hsmall.trans_le hr) (by linarith)]
    exact bernoulliLSConstant_le_gamma q hq (1-r) (by linarith) (by linarith)

end CyclicBH
