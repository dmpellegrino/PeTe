import RosWeightedLargeDistFrame
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n M N : ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

def largeDistJoin (T : (Fin n → K) →ₗ[K] (Fin M → K))
    (S : (Fin n → K) →ₗ[K] (Fin N → K)) :
    (Fin n → K) →ₗ[K] (Fin (M+N) → K) where
  toFun x := Fin.append (T x) (S x)
  map_add' x y := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' r x := by funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

theorem largeDistJoin_power (hp : 0 < p.toReal)
    (T : (Fin n → K) →ₗ[K] (Fin M → K)) (S : (Fin n → K) →ₗ[K] (Fin N → K))
    (x : Fin n → K) :
    RosComplex.lp p (largeDistJoin T S x)^p.toReal =
      RosComplex.lp p (T x)^p.toReal+RosComplex.lp p (S x)^p.toReal := by
  rw [lp_pow_general p hp, lp_pow_general p hp, lp_pow_general p hp, Fin.sum_univ_add]
  simp [largeDistJoin]

theorem large_dist_normalize (w : Fin n → ℝ) (d : ℝ) (hf : Fits p (K:=K) w d N) :
    ∃ S : (Fin n → K) →ₗ[K] (Fin N → K), ∀ x,
      X p w x ≤ RosComplex.lp p (S x) ∧ RosComplex.lp p (S x) ≤ d*X p w x := by
  obtain ⟨a,ha,T,hT⟩ := hf
  let S := ((a⁻¹:ℝ):K) • T
  refine ⟨S,?_⟩
  intro x
  have hs : RosComplex.lp p (S x) = a⁻¹*RosComplex.lp p (T x) := by
    change ‖((a⁻¹:ℝ):K) • (WithLp.equiv p (Fin N → K)).symm (T x)‖ = _
    rw [norm_smul]
    simp [RosComplex.lp,abs_of_pos ha]
  rw [hs,le_inv_mul_iff₀ ha,inv_mul_le_iff₀ ha]
  exact ⟨by simpa [mul_comm] using (hT x).1,by simpa [mul_assoc] using (hT x).2⟩

def largeDistTailWeights (w : Fin n → ℝ) (k : Fin (n+1)) (t : ℝ) : Fin n → ℝ :=
  fun i => if k.val ≤ i.val then w i/t else 0

theorem largeDistTail_variance (w : Fin n → ℝ) (k : Fin (n+1)) (t : ℝ) (x : Fin n → K) :
    (∑ i, (largeDistTailWeights w k t i*‖x i‖)^2) =
      (∑ i, if k.val ≤ i.val then (w i*‖x i‖)^2 else 0)/t^2 := by
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  unfold largeDistTailWeights
  split <;> simp [div_mul_eq_mul_div,mul_pow,div_pow]

theorem largeDistTail_cost (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (k : Fin (n+1)) (t : ℝ) (ht : 1 ≤ t) :
    costAt p (largeDistTailWeights w k t) 1 0 ≤ costAt p w t k := by
  have ht0 : 0 < t := by linarith
  have hr : 0 < 2*p.toReal/(p.toReal-1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p.toReal := by linarith
  unfold costAt
  simp only [Fin.val_zero,Nat.cast_zero,Real.zero_rpow (show p.toReal/2 ≠ 0 by linarith),
    Real.one_rpow,div_one,zero_add,zero_le,if_true]
  have he : (∑ i, largeDistTailWeights w k t i ^ (2*p.toReal/(p.toReal-1))) =
      (∑ i, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0) / t^(2*p.toReal/(p.toReal-1)) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    unfold largeDistTailWeights
    split
    · rw [Real.div_rpow (hw i) ht0.le]
    · rw [Real.zero_rpow hr.ne',zero_div]
  rw [he,Real.div_rpow (sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | positivity) (Real.rpow_nonneg ht0.le _),
    ← Real.rpow_mul ht0.le,
    show 2*p.toReal/(p.toReal-1)*(p.toReal-1)=2*p.toReal by field_simp [show p.toReal-1 ≠ 0 by linarith]]
  exact le_add_of_nonneg_left (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg ht0.le _))

#print axioms largeDistJoin_power
#print axioms large_dist_normalize
#print axioms largeDistTail_variance
#print axioms largeDistTail_cost
end
end RosWeighted
