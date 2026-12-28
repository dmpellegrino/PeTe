import RosWeightedGeomCost
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem symmetric_cost_formula (hp : 2 < p.toReal) (w d : ℝ) (hw : 0 ≤ w)
    (k : Fin (n+1)) :
    costAt p (fun _ : Fin n => w) d k =
      (k.val:ℝ)^(p.toReal/2)/d^p.toReal +
      ((n:ℝ)-(k.val:ℝ))^(p.toReal-1)*w^(2*p.toReal)/d^(2*p.toReal) := by
  have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hsub : 0 ≤ (n:ℝ)-(k.val:ℝ) := sub_nonneg.mpr (by exact_mod_cast hkn)
  have hsum : (∑ i : Fin n, if k.val ≤ i.val then w^(2*p.toReal/(p.toReal-1)) else 0) =
      ((n:ℝ)-(k.val:ℝ))*w^(2*p.toReal/(p.toReal-1)) := by
    by_cases h : k.val = n
    · simp [h,not_le_of_gt]
    · let j : Fin n := ⟨k.val,lt_of_le_of_ne hkn h⟩
      change (∑ i : Fin n, if j ≤ i then w^(2*p.toReal/(p.toReal-1)) else 0) = _
      rw [← sum_filter]
      have hfilter : (univ.filter fun i : Fin n => j ≤ i) = Ici j := by ext i; simp
      rw [hfilter,sum_const,Fin.card_Ici,nsmul_eq_mul,Nat.cast_sub hkn]
  unfold costAt
  rw [hsum,Real.mul_rpow hsub (Real.rpow_nonneg hw _),← Real.rpow_mul hw,
    show 2*p.toReal/(p.toReal-1)*(p.toReal-1)=2*p.toReal by field_simp [show p.toReal-1 ≠ 0 by linarith]]
theorem symmetric_F_upper (hp : 2 < p.toReal) (w d : ℝ) (hw : 0 ≤ w) :
    F p (fun _ : Fin n => w) d ≤ (n:ℝ)+min
      ((n:ℝ)^(p.toReal/2)/d^p.toReal)
      ((n:ℝ)^(p.toReal-1)*w^(2*p.toReal)/d^(2*p.toReal)) := by
  rw [add_min]
  apply le_min
  · let k : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
    have h := F_le_cutoff p (fun _ : Fin n => w) d k
    rw [symmetric_cost_formula p hp w d hw] at h
    simpa [k,Real.zero_rpow (show p.toReal-1 ≠ 0 by linarith)] using h
  · let k : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
    have h := F_le_cutoff p (fun _ : Fin n => w) d k
    rw [symmetric_cost_formula p hp w d hw] at h
    simpa [k,Real.zero_rpow (show p.toReal/2 ≠ 0 by linarith)] using h
#print axioms symmetric_cost_formula
#print axioms symmetric_F_upper
end
end RosWeighted
