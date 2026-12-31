import RosWeightedEndpointSparseActual
open Finset
namespace RosWeighted
noncomputable section

variable {K : Type} [RCLike K] [InnerProductSpace ℝ K]

/-- A single basis vector furnishes the sharp finite-scale obstruction. -/
theorem endpoint_critical_finite (p : ℝ) (hp : 2 < p) (t m N : ℕ) (ht : 2≤t)
    (hm : (t:ℝ)^(p/2+2) ≤ m) (C : ℝ) (hC : 0 ≤ C)
    (T : (Fin (t*m) → K) →ₗ[K] (Fin N → K))
    (hT : ∀ x, endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ C*endpointXPower p ((m:ℝ)^(-(1/2-1/p))) x) :
    2 ≤ C*(1+((2:ℝ)^(p/2)/(t:ℝ)^(p/2-1))) := by
  classical
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hm0 : 0 < (m:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hm' : 0 < m := by exact_mod_cast hm0
  have htm : 0 < t*m := Nat.mul_pos (by omega) hm'
  let i : Fin (t*m) := ⟨0,htm⟩
  let x : Fin (t*m) → K := Pi.single i 1
  have hx : endpointPower p x=1 := by
    unfold endpointPower
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hji
      simp [x,Pi.single_eq_of_ne hji,Real.zero_rpow (by linarith : p ≠ 0)]
    · simp
  have hsupp : ∀ j∉ ({i}:Finset _), x j=0 := by
    intro j hj
    simp only [mem_singleton] at hj
    exact Pi.single_eq_of_ne hj 1
  obtain ⟨y,hx1,hy1,hyp,hym⟩ := endpoint_actual_sparse_witness p (t:ℝ) (m:ℝ) hp
    (by exact_mod_cast ht) hm
    (by simp) {i} (by
      rw [card_singleton,Nat.cast_one]
      have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1≤t by omega)
      nlinarith) x hsupp hx
  apply endpoint_universal_lower p C ((2:ℝ)^(p/2)/(t:ℝ)^(p/2-1)) hp (T x) (T y)
  · exact hx1.symm.trans_le (hT x).1
  · exact hy1.symm.trans_le (hT y).1
  · rw [← map_add]
    exact (hT (x+y)).2.trans (mul_le_mul_of_nonneg_left hyp hC)
  · rw [← map_sub]
    exact (hT (x-y)).2.trans (mul_le_mul_of_nonneg_left hym hC)

/-- No power distortion constant strictly less than two works for all
finite dimensions and all symmetric weights (for either scalar field). -/
theorem endpoint_critical_lower (p : ℝ) (hp : 2 < p) (C : ℝ) (hC : 0 ≤ C)
    (hfits : ∀ n : ℕ, ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∃ N : ℕ, ∃ T : (Fin n → K) →ₗ[K] (Fin N → K),
        ∀ x, endpointXPower p w x ≤ endpointPower p (T x) ∧
          endpointPower p (T x) ≤ C*endpointXPower p w x) :
    2 ≤ C := by
  by_contra! hC2
  let q := p/2-1
  have hq : 0 < q := by dsimp [q]; linarith
  let A := C*(2:ℝ)^(p/2)/(2-C)
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) (by linarith)
  obtain ⟨t,ht⟩ := exists_nat_gt (max 2 ((A+1)^(1/q)))
  have ht2 : (2:ℝ)≤t := (le_max_left _ _).trans ht.le
  have ht0 : 0 < (t:ℝ) := by linarith
  have htA : (A+1)^(1/q)<(t:ℝ) := (le_max_right _ _).trans_lt ht
  have hB := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity : 0 ≤ A+1) _) htA hq
  rw [← Real.rpow_mul (by positivity : 0 ≤ A+1),show (1/q)*q=1 by field_simp,Real.rpow_one] at hB
  let B := (t:ℝ)^q
  have hB0 : 0 < B := Real.rpow_pos_of_pos ht0 _
  have hAB : A < B := lt_trans (by linarith) hB
  have hCgap : C*(2:ℝ)^(p/2) < (2-C)*B := by
    have h' := (div_lt_iff₀ (show 0 < 2-C by linarith)).mp hAB
    simpa [mul_comm] using h'
  let m := ⌈(t:ℝ)^(p/2+2)⌉₊
  have hm : (t:ℝ)^(p/2+2) ≤ m := Nat.le_ceil _
  have hm0 : 0 < (m:ℝ) := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hm1 : 1 ≤ (m:ℝ) := by
    have hm' : 0 < m := by exact_mod_cast hm0
    exact_mod_cast (Nat.succ_le_of_lt hm')
  let w := (m:ℝ)^(-(1/2-1/p))
  have hw0 : 0 < w := Real.rpow_pos_of_pos hm0 _
  have hw1 : w ≤ 1 := by
    have hα : 0 ≤ 1/2-1/p := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < p)).mpr (by linarith))
    exact Real.rpow_le_one_of_one_le_of_nonpos hm1 (neg_nonpos.mpr hα)
  obtain ⟨N,T,hT⟩ := hfits (t*m) w hw0 hw1
  have h' := endpoint_critical_finite p hp t m N (by exact_mod_cast ht2) hm C hC T hT
  change 2 ≤ C*(1+(2:ℝ)^(p/2)/B) at h'
  have h'' : C*((2:ℝ)^(p/2)/B) < 2-C := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hB0).mpr hCgap
  linarith [mul_add C 1 ((2:ℝ)^(p/2)/B)]

#print axioms endpoint_critical_finite
#print axioms endpoint_critical_lower
end
end RosWeighted
