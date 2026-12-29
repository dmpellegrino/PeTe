import VectorsD
import RealPolyD
import PairNormalD
import IntervalD
import ParityD
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Radial
set_option maxHeartbeats 600000 in
theorem smallBallD {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (gaussian (VecD m n)).real {a | realSupD (√2 • a) ≤ u*√((full m n).card:ℝ)} ≤
      4*((n:ℝ)+1)*u^2 := by
  let _ : NeZero n := ⟨by omega⟩
  let i : Fin n := ⟨0,by omega⟩
  let v := signVecD m i
  let w := fun b => ‖v b‖⁻¹ • v b
  let t := u*√((n:ℝ)+1)
  have hN : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hcard (b : Bool) : ((full m n).card:ℝ) ≤ ((n:ℝ)+1)*‖v b‖^2 := by
    unfold v
    rw [signNormD]
    exact_mod_cast parityD hm hn i b
  have hp (b : Bool) : 0 < ‖v b‖ := by
    by_contra! h
    have h0 := le_antisymm h (norm_nonneg _)
    have h1 := hcard b
    rw [h0] at h1
    nlinarith
  have hw (b : Bool) : ‖w b‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hp b)),inv_mul_cancel₀ (hp b).ne']
  have ho : inner ℝ (w true) (w false) = 0 := by
    unfold w v
    rw [real_inner_smul_left,real_inner_smul_right,signOrthD,mul_zero,mul_zero]
  have bound (a : VecD m n) (ha : realSupD (√2 • a) ≤ u*√((full m n).card:ℝ))
      (b : Bool) : |√2 * inner ℝ (w b) a| ≤ t := by
    have hb := (blockBoundD (√2 • a) i b).trans ha
    rw [← signInnerD,real_inner_smul_right] at hb
    have hs := sqrt_le_sqrt (hcard b)
    rw [sqrt_mul (by positivity),sqrt_sq (norm_nonneg _)] at hs
    unfold w
    rw [real_inner_smul_left,mul_left_comm,abs_mul,abs_of_pos (inv_pos.mpr (hp b)),
      inv_mul_le_iff₀ (hp b)]
    exact hb.trans ((mul_le_mul_of_nonneg_left hs hu).trans_eq (by unfold t; ring))
  have ht : 0 ≤ t := by unfold t; positivity
  have h := pairNormalD _ _ (hw true) (hw false) ho t
  refine le_trans (le_trans (measureReal_mono ?_) h.le) ?_
  · intro a ha
    exact ⟨bound a ha true,bound a ha false⟩
  · refine (pow_le_pow_left₀ measureReal_nonneg (intervalD ht) 2).trans_eq ?_
    unfold t
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
    ring
#print axioms smallBallD
end TypicalBH
