import RosWeightedSymmetricCost
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem F_full_head (hp : 2 < p.toReal) (w : Fin n → ℝ) (d : ℝ) :
    F p w d ≤ (n:ℝ)+(n:ℝ)^(p.toReal/2)/d^p.toReal := by
  let k : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  have h := F_le_cutoff p w d k
  unfold costAt at h
  simpa [k,Real.zero_rpow (show p.toReal-1 ≠ 0 by linarith),not_le_of_gt] using h
theorem F_geom_min (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : Antitone w) (R : ℝ) (hR : 1 ≤ R)
    (hS : (∑ i, (w i)^2) ≤ R) (hn : (n:ℝ) ≤ R^(p.toReal/2)) (hn0 : 0 < n) :
    F p w 1 ≤ (2+(2:ℝ)^(p.toReal/2))*min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2))) := by
  have h := F_geom_power p hp w hw hm R hR hS hn
  have h' := F_full_head p hp w 1
  rw [Real.one_rpow,div_one] at h'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hnp : (n:ℝ) ≤ (n:ℝ)^(p.toReal/2) := by
    conv => lhs; rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (by nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (p.toReal/2)) (Real.rpow_nonneg (Nat.cast_nonneg n) (p.toReal/2))]) h

/-- Cutoff bound for a vector supported on the first l coordinates. -/
theorem F_step_upper (hp : 2 < p.toReal) (l : ℕ) (hl : l ≤ n) (a d : ℝ) :
    F p (fun i : Fin n => if i.val < l then a else 0) d ≤ (n:ℝ)+(l:ℝ)^(p.toReal/2)/d^p.toReal := by
  let k : Fin (n+1) := ⟨l,Nat.lt_succ_of_le hl⟩
  have h := F_le_cutoff p (fun i : Fin n => if i.val < l then a else 0) d k
  have hz : (∑ i : Fin n, if k.val ≤ i.val then (if i.val < l then a else 0)^(2*p.toReal/(p.toReal-1)) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases hli : l ≤ i.val
    · simp [k,hli,not_lt_of_ge hli,Real.zero_rpow (show 2*p.toReal/(p.toReal-1) ≠ 0 by exact div_ne_zero (by linarith) (by linarith))]
    · simp [k,hli]
  unfold costAt at h
  rw [hz,Real.zero_rpow (show p.toReal-1 ≠ 0 by linarith),zero_div,add_zero] at h
  exact h
#print axioms F_full_head
#print axioms F_geom_min
#print axioms F_step_upper
end
end RosWeighted
