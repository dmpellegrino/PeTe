import CrossSign
import CrossMoment

noncomputable section
namespace Helson
open MeasureTheory Set

variable {q : ℝ} {d : ℝ → ℝ} {t : ℝ}

def crossExpr (q b t : ℝ) (d : ℝ → ℝ) (x : ℝ) :=
  (Real.log b - 1/(q+1))*d x - Real.log x*d x + (1/(q+1))*(max (x-t) 0*d x)

theorem cross_point (hq : -1 < q) (ho : TailOrder q d)
    {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1)
    (hd : ∀ x ∈ Ioo (0:ℝ) b, 0 < d x) (hu : ∀ x ∈ Ioc b 1, d x ≤ 0)
    (ht : 0 < t) :
    ∃ K : ℝ, ∀ x ∈ Ioc (0:ℝ) 1,
      (Ioc 0 b).indicator (fun y => K * balanceWeight q b y) x ≤ crossExpr q b t d x := by
  let c := Real.exp (Real.log b - 1/(q+1))
  have hq' : 0 < 1/(q+1) := one_div_pos.mpr (by linarith)
  have hc : c ∈ Ioo (0:ℝ) b := ⟨Real.exp_pos _, by
    rw [show c = Real.exp (Real.log b - 1/(q+1)) from rfl, ← Real.log_lt_log_iff (Real.exp_pos _) hb.1, Real.log_exp]
    exact sub_lt_self _ hq'⟩
  have he : Real.log c = Real.log b - 1/(q+1) := Real.log_exp _
  let K := d c / c^q
  refine ⟨K, ?_⟩
  intro x hx
  have nonneg (hle : b ≤ x) (hn : d x ≤ 0) : 0 ≤ crossExpr q b t d x := by
    have h1 : max (x-t) 0 ≤ 1 := max_le ((sub_le_self _ ht.le).trans hx.2) zero_le_one
    have h2 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.log_le_log hb.1 hle)) hn
    have h3 := mul_nonneg hq'.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) hn)
    unfold crossExpr
    linarith only [h2,h3]
  by_cases h : x ≤ b
  · have hx' : x ∈ Ioc (0:ℝ) b := ⟨hx.1,h⟩
    rw [indicator_of_mem hx']
    rcases le_total 0 (d x) with hpos|hneg
    · have hy := tangent_cross ho hc hb.2 hd hx'
      rw [he] at hy
      unfold crossExpr K balanceWeight
      linarith only [hy, mul_nonneg hq'.le (mul_nonneg (le_max_right (x-t) 0) hpos)]
    · have hxB : b ≤ x := le_of_not_gt fun hlt => not_le_of_gt (hd x ⟨hx.1,hlt⟩) hneg
      have hk : 0 ≤ K := (div_pos (hd c hc) (Real.rpow_pos_of_pos hc.1 q)).le
      apply le_trans _ (nonneg hxB hneg)
      apply mul_nonpos_of_nonneg_of_nonpos hk
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_le_log hb.1 hxB])
        (Real.rpow_nonneg hx.1.le _)
  · rw [indicator_of_not_mem (show x ∉ Ioc (0:ℝ) b from fun h' => h h'.2)]
    exact nonneg (le_of_not_ge h) (hu x ⟨lt_of_not_ge h,hx.2⟩)

#print axioms cross_point
end Helson
