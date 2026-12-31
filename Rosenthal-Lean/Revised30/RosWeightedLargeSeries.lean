import RosWeightedTailSeries
import RosWeightedFiniteMinkowski
open Finset
namespace RosWeighted
noncomputable section

theorem rank_root_split (p C P T r : ℝ) (hp : 1 < p)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hT : 0 ≤ T) (hr : 0 < r) :
    r*(C*(P/r^(p+1)+T/r))^(1/p) ≤
      C^(1/p)*(r^(-1/p)*P^(1/p)+r^(1/(p/(p-1)))*T^(1/p)) := by
  have hp0 : 0 < p := by linarith
  have hβ : 0 ≤ 1/p := by positivity
  have hβ1 : 1/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have hu : 0 ≤ P/r^(p+1) := by positivity
  have hv : 0 ≤ T/r := by positivity
  have h := Real.rpow_add_le_add_rpow hu hv hβ hβ1
  rw [Real.mul_rpow hC (add_nonneg hu hv)]
  calc
    _ ≤ r*(C^(1/p)*((P/r^(p+1))^(1/p)+(T/r)^(1/p))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hC _)) hr.le
    _ = _ := by
      have h1 : r*(P/r^(p+1))^(1/p) = r^(-1/p)*P^(1/p) := by
        rw [Real.div_rpow hP (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
          div_eq_mul_inv, ← Real.rpow_neg hr.le]
        rw [show r*(P^(1/p)*r^(-((p+1)*(1/p)))) = P^(1/p)*(r*r^(-((p+1)*(1/p)))) by ring]
        have hmul : r*r^(-((p+1)*(1/p))) = r^(1 + -((p+1)*(1/p))) := by
          rw [Real.rpow_add hr,Real.rpow_one]
        rw [hmul]
        have he : 1 + -((p+1)*(1/p)) = -1/p := by field_simp <;> ring
        rw [he]
        ring
      have h2 : r*(T/r)^(1/p) = r^(1/(p/(p-1)))*T^(1/p) := by
        rw [Real.div_rpow hT hr.le,div_eq_mul_inv,← Real.rpow_neg hr.le]
        rw [show r*(T^(1/p)*r^(-(1/p))) = T^(1/p)*(r*r^(-(1/p))) by ring]
        have hmul : r*r^(-(1/p)) = r^(1 + -(1/p)) := by
          rw [Real.rpow_add hr,Real.rpow_one]
        rw [hmul]
        have he : 1 + -(1/p) = 1/(p/(p-1)) := by field_simp <;> ring
        rw [he]
        ring
      rw [show r*(C^(1/p)*((P/r^(p+1))^(1/p)+(T/r)^(1/p))) =
        C^(1/p)*(r*(P/r^(p+1))^(1/p)+r*(T/r)^(1/p)) by ring,h1,h2]

noncomputable def largeSeriesConstant (p C : ℝ) : ℝ :=
  1 + C^(1/p)*(1/(1-(2:ℝ)^(-1/p)) + tailSeriesConstant p)

/-- The full large-rank Minkowski estimate, from individual rank moments
and the deterministic dyadic block budget. Rank 1 is treated separately. -/
theorem large_series_bound {I : Type} [Fintype I] (N : ℕ) (p C : ℝ)
    (hp : 1 < p) (hC : 0 ≤ C)
    (L P : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) (hP : ∀ j, 0 ≤ P j)
    (hm : Antitone L) (hb : ∑ j ∈ range (2^N), (L j)^(1/(p-1)) ≤ 1)
    (Y : ℕ → I → ℝ) (hY : ∀ a i, 0 ≤ Y a i)
    (hY0 : finiteLp p (Y 0) ≤ (∑ j ∈ range (2^N), P j)^(1/p))
    (hYlarge : ∀ a ∈ range N, finiteLp p (Y (a+1)) ≤
      (C*((∑ j ∈ range (2^N), P j)/((2:ℝ)^(a+1))^(p+1) +
        (∑ j ∈ Ico (2^a) (2^N), L j*P j)/((2:ℝ)^(a+1))))^(1/p)) :
    finiteLp p (fun i => Y 0 i + ∑ a ∈ range N, (2:ℝ)^(a+1)*Y (a+1) i) ≤
      largeSeriesConstant p C*(∑ j ∈ range (2^N), P j)^(1/p) := by
  let Q := ∑ j ∈ range (2^N), P j
  let β := 1/p
  have hp0 : 0 < p := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hQ : 0 ≤ Q := sum_nonneg fun j _ => hP j
  have hmink := finiteLp_sum (I:=I) (range N) p hp.le
    (fun a i => (2:ℝ)^(a+1)*Y (a+1) i) (fun a i => mul_nonneg (by positivity) (hY _ _))
  have hmink' := finiteLp_add p hp.le (Y 0)
    (fun i => ∑ a ∈ range N, (2:ℝ)^(a+1)*Y (a+1) i) (hY 0)
    (fun i => sum_nonneg fun a _ => mul_nonneg (by positivity) (hY _ _))
  simp_rw [finiteLp_scale p hp0 _ (by positivity : 0 ≤ (2:ℝ)^(_+1)) _ (hY _)] at hmink
  have hsum : ∑ a ∈ range N, (2:ℝ)^(a+1)*finiteLp p (Y (a+1)) ≤
      C^β*(∑ a ∈ range N, ((2:ℝ)^(a+1))^(-β)*Q^β +
           ∑ a ∈ range N, ((2:ℝ)^(a+1))^(1/(p/(p-1)))*
             (∑ j ∈ Ico (2^a) (2^N), L j*P j)^β) := by
    have h := sum_le_sum (s:=range N) (fun a ha =>
      (mul_le_mul_of_nonneg_left (hYlarge a ha) (show 0 ≤ (2:ℝ)^(a+1) by positivity)).trans
      (rank_root_split p C Q (∑ j ∈ Ico (2^a) (2^N), L j*P j) ((2:ℝ)^(a+1))
        hp hC hQ (sum_nonneg fun j _ => mul_nonneg (hL j) (hP j)) (by positivity)))
    have he : -1/p = -β := by dsimp [β]; ring
    rw [he] at h
    simpa only [mul_add, sum_add_distrib,← mul_sum] using h
  have hnegative : ∑ a ∈ range N, ((2:ℝ)^(a+1))^(-β) ≤ 1/(1-(2:ℝ)^(-β)) := by
    apply le_trans _ (dyadic_negative_sum β hβ N)
    apply sum_le_sum
    intro a ha
    have he : ((2:ℝ)^a) ≤ (2:ℝ)^(a+1) := by
      rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0:ℝ)≤2) a]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith)
  have ht := dyadic_tail_series N p hp L P hL hP hm hb
  calc
    _ ≤ finiteLp p (Y 0) + finiteLp p (fun i => ∑ a ∈ range N,(2:ℝ)^(a+1)*Y (a+1) i) := hmink'
    _ ≤ _ := add_le_add hY0 hmink
    _ ≤ _ := add_le_add_left hsum _
    _ ≤ Q^β + C^β*((1/(1-(2:ℝ)^(-β)))*Q^β + tailSeriesConstant p*Q^β) := by
      rw [← sum_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hnegative (Real.rpow_nonneg hQ _)) ht)
        (Real.rpow_nonneg hC _)) _
    _ = _ := by dsimp [largeSeriesConstant,β,Q]; ring_nf

#print axioms large_series_bound
end
end RosWeighted
