import RosWeightedLargeDistRoot
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

/-- Weighted tail compression and head grouping yield dimension O(F_t) and distortion O(t). -/
theorem large_dist_upper (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hframe : EuclideanFrame p.toReal K A C) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∀ (t : ℝ), 1 ≤ t →
      ∃ N : ℕ, (N:ℝ) ≤ B*F p w t ∧ Fits p (K:=K) w (D*t) N ∧ FitsY p (K:=K) w (D*t) N := by
  let r := p.toReal
  have hr : 0 < r := by dsimp [r]; linarith
  have h2 : (2:ℝ)^(1/r) < 2 := by
    calc
      _ < (2:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((div_lt_iff₀ hr).2 (by dsimp [r]; linarith))
      _ = 2 := Real.rpow_one _
  obtain ⟨δ,hδ,hδ1,hδβ,hxd,hxe⟩ := near_delta r beta 2 2 (by dsimp [r]; linarith) hbeta h2 (by norm_num)
  obtain ⟨D₀,hD₀,htail⟩ := near_upper_at_cutoff p hp beta hbeta phaseOK hsampling A C hA hC hframe δ hδ hδ1 hδβ
  let B := D₀+A*(2:ℝ)^r
  let D := 2*(((2:ℝ)^r+C)*(2:ℝ)^(r/2-1))^(1/r)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨B,D,by dsimp [B]; positivity,hD,?_⟩
  intro n hn w hw hw1 t ht
  have ht0 : 0<t := by linarith
  obtain ⟨k,hk⟩ := F_attained p w t
  let v := largeDistTailWeights w k t
  have hv0 i : 0 ≤ v i := by unfold v largeDistTailWeights; split <;> first | positivity | exact div_nonneg (hw i) ht0.le
  have hv1 i : v i ≤ 1 := by
    unfold v largeDistTailWeights
    split
    · exact (div_le_iff₀ ht0).2 (by simpa using (hw1 i).trans ht)
    · norm_num
  obtain ⟨M,hM,hX,hY⟩ := htail n hn v hv0 hv1 0
  obtain ⟨T,hT⟩ := large_dist_normalize p v 2 (fits_increase p v hxd hX)
  obtain ⟨L,hL,S,hS⟩ := large_dist_head_blocks r hp A C hA hC hframe (k:=k.val) t ht
  let U := largeDistJoin T (S.comp (weightedHead w k))
  have hN : ((M+L:ℕ):ℝ) ≤ B*F p w t := by
    have hcost := largeDistTail_cost p hp w hw k t ht
    have hcost0 : 0 ≤ costAt p w t k := by
      unfold costAt
      exact add_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg ht0.le _))
        (div_nonneg (Real.rpow_nonneg (sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | positivity) _) (Real.rpow_nonneg ht0.le _))
    have hhead : (k.val:ℝ)+(k.val:ℝ)^(r/2)/t^r ≤ (n:ℝ)+costAt p w t k := by
      have hkn : (k.val:ℝ) ≤ n := by exact_mod_cast (show k.val ≤ n by omega)
      unfold costAt
      have htail0 : 0 ≤ (∑ i : Fin n, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0)^(p.toReal-1)/t^(2*p.toReal) :=
        div_nonneg (Real.rpow_nonneg (sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | positivity) _) (Real.rpow_nonneg ht0.le _)
      dsimp [r] at *
      linarith
    have hm := hM.trans (mul_le_mul_of_nonneg_left (add_le_add_left hcost _) hD₀.le)
    have hl := hL.trans (mul_le_mul_of_nonneg_left hhead (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)))
    rw [Nat.cast_add,hk]
    dsimp [B]
    nlinarith
  refine ⟨M+L,hN,?_⟩
  apply large_dist_root p hp C t hC ht w U
  intro x
  let a := RosComplex.lp p x^r
  let b := ∑ i, if i.val < k.val then (w i*‖x i‖)^2 else 0
  let c := ∑ i, if k.val ≤ i.val then (w i*‖x i‖)^2 else 0
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := by unfold b; exact sum_nonneg fun i _ => by split <;> positivity
  have hc : 0 ≤ c := by unfold c; exact sum_nonneg fun i _ => by split <;> positivity
  have hbc : b+c=∑ i, (w i*‖x i‖)^2 := by
    unfold b c
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases hh : i.val < k.val
    · simp [hh,not_le_of_gt hh]
    · simp [hh,le_of_not_gt hh]
  have hv : (X p v x)^r = max a (c^(r/2)/t^r) := by
    rw [critical_generic_X_power p hp v x]
    change max a ((∑ i, (v i*‖x i‖)^2)^(r/2)) = _
    rw [largeDistTail_variance w k t x,Real.div_rpow hc (sq_nonneg t),← Real.rpow_two,
      ← Real.rpow_mul ht0.le,show (2:ℝ)*(r/2)=r by ring]
  have hTlo := Real.rpow_le_rpow (X_nonneg p v x) (hT x).1 hr.le
  have hThi := Real.rpow_le_rpow (norm_nonneg _) (hT x).2 hr.le
  change (X p v x)^r ≤ RosComplex.lp p (T x)^r at hTlo
  change RosComplex.lp p (T x)^r ≤ (2*X p v x)^r at hThi
  rw [hv] at hTlo
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (X_nonneg p v x),hv] at hThi
  have hSbound := hS (weightedHead w k x)
  rw [weightedHead_second w k hw x] at hSbound
  change b^(r/2)/t^r ≤ _ ∧ _ ≤ C*b^(r/2) at hSbound
  have hnum := large_dist_numeric r hp C t a b c (RosComplex.lp p (T x)^r)
    (∑ j, ‖S (weightedHead w k x) j‖^r) hC ht ha hb hc
    ((le_max_left _ _).trans hTlo) ((le_max_right _ _).trans hTlo) hThi hSbound.1 hSbound.2
  dsimp only at hnum
  rw [hbc,← critical_generic_X_power p hp w x] at hnum
  have hU : RosComplex.lp p (U x)^r=RosComplex.lp p (T x)^r+(∑ j, ‖S (weightedHead w k x) j‖^r) := by
    dsimp [U,r]
    rw [largeDistJoin_power p hr]
    congr 1
    rw [lp_pow_general p hr]
    rfl
  rw [← hU] at hnum
  exact hnum

#print axioms large_dist_upper
end
end RosWeighted
