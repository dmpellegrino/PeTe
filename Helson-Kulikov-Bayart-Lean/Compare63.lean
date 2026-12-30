import Averaged62
noncomputable section
namespace Helson
open Real Set

theorem compare63 {r b a : ℝ} (hr : 1 ≤ r) (hb : 1 < b) (hba : b ≤ a) (ha : a ≤ 2)
    {Z : ℝ → ℝ} (hd : ∀ p ∈ Set.Icc b a, ∃ d : ℝ,
      HasDerivAt (fun t => Real.log (Z t)/(r*t)) d p ∧
      r*p^2*d ≤ multiplierConstant/2 * Real.log (Real.exp 1/(p-1))) :
    Real.log (Z a)/(r*a) - Real.log (Z b)/(r*b) ≤
      multiplierConstant/2 * ((a-1)*Real.log (Real.exp 2/(a-1))) := by
  let C := multiplierConstant/2
  let F := fun t => log (Z t)/(r*t)
  let G := fun t : ℝ => C*((t-1)*(2-log (t-1))) - F t
  have hc : 0 ≤ C := div_nonneg multiplierConstant_pos.le (by norm_num)
  have step (p : ℝ) (hp : p ∈ Icc b a) : ∃ e, HasDerivAt G e p ∧ 0 ≤ e := by
    obtain ⟨d,df,h⟩ := hd p hp
    have h1 := hb.trans_le hp.1
    have h2 := hp.2.trans ha
    have h0 := sub_pos.mpr h1
    rw [log_div (exp_pos _).ne' h0.ne',log_exp] at h
    have hlog := log_nonpos h0.le (show p-1 ≤ 1 by linarith)
    have hw : d ≤ C*(1-log (p-1)) := by
      rcases le_total d 0 with hneg|hpos
      · exact hneg.trans (mul_nonneg hc (by linarith))
      have hsq : 1 ≤ p^2 := by nlinarith
      have hmul : 1 ≤ r*p^2 := one_le_mul_of_one_le_of_one_le hr hsq
      exact (le_mul_of_one_le_left hpos hmul).trans h
    have dx : HasDerivAt (fun t : ℝ => t-1) 1 p := (hasDerivAt_id' p).sub_const 1
    have dg := ((dx.mul ((dx.log h0.ne').const_sub 2)).const_mul C).sub df
    refine ⟨_,dg,?_⟩
    dsimp
    rw [mul_neg, mul_one_div_cancel h0.ne']
    linarith
  have mg : MonotoneOn G (Icc b a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro p hp
      obtain ⟨e,he,_⟩ := step p hp
      exact he.continuousAt.continuousWithinAt
    · intro p hp
      obtain ⟨e,he,_⟩ := step p (interior_subset hp)
      exact he.differentiableAt.differentiableWithinAt
    · intro p hp
      obtain ⟨e,he,hn⟩ := step p (interior_subset hp)
      rwa [he.deriv]
  have h := mg (left_mem_Icc.mpr hba) (right_mem_Icc.mpr hba) hba
  have hl := log_nonpos (sub_pos.mpr hb).le (show b-1 ≤ 1 by linarith)
  have ht := mul_nonneg hc (mul_nonneg (sub_pos.mpr hb).le (show 0 ≤ 2-log (b-1) by linarith))
  rw [log_div (exp_pos _).ne' (sub_pos.mpr (hb.trans_le hba)).ne',log_exp]
  change F a - F b ≤ C * ((a-1)*(2-log (a-1)))
  unfold G at h
  linarith only [h,ht]

#print axioms compare63
end Helson
