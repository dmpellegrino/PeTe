import APSS_GridIsolationCount

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem gridIsolation_fraction {m b k : ℕ} (hb : 0 < b) (hk : 0 < k) (hkm : k ≤ m) :
    ((b:ℝ)*((b:ℝ)-1)^(k-1)*(b:ℝ)^(m-k))/(b:ℝ)^m =
      (((b:ℝ)-1)/(b:ℝ))^(k-1) := by
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [div_pow]
  have he : m = (k-1)+(m-k)+1 := by omega
  apply (div_eq_div_iff (pow_ne_zero _ hb0) (pow_ne_zero _ hb0)).mpr
  have hm : (b:ℝ)^m = (b:ℝ)^(k-1)*(b:ℝ)^(m-k)*(b:ℝ) := by
    conv_lhs => rw [he,pow_succ,pow_add]
  rw [hm]
  ring

/-- The exact elementary isolation probability lower bound from the manuscript. -/
theorem gridIsolation_fraction_ge_exp_neg_one {b k : ℕ} (hb : 0 < b)
    (hk : 0 < k) (hkb : k ≤ b) :
    Real.exp (-1) ≤ (((b:ℝ)-1)/(b:ℝ))^(k-1) := by
  by_cases hb1 : b = 1
  · have hk1 : k = 1 := by omega
    subst b
    subst k
    simp
  have hb2 : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  let x := ((b:ℝ)-1)/(b:ℝ)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by dsimp [x]; apply (div_le_iff₀ (by positivity : 0 < (b:ℝ))).mpr; linarith
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have hinv : x⁻¹ = (b:ℝ)/((b:ℝ)-1) := by dsimp [x]; rw [inv_div]
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  rw [Real.log_inv,hinv] at H
  have h := mul_le_mul_of_nonneg_right H (by linarith : 0 ≤ (b:ℝ)-1)
  have hR : ((b:ℝ)/((b:ℝ)-1)-1)*((b:ℝ)-1) = 1 := by rw [sub_mul,div_mul_cancel₀ _ (by linarith : (b:ℝ)-1 ≠ 0)]; ring
  rw [hR] at h
  have hcast : ((k-1:ℕ):ℝ) ≤ (b:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    exact sub_le_sub_right (by exact_mod_cast hkb) _
  have hl : (-1:ℝ) ≤ ((k-1:ℕ):ℝ)*Real.log x := by
    have H' := mul_le_mul_of_nonpos_right hcast hlog
    linarith
  calc
    _ ≤ Real.exp (((k-1:ℕ):ℝ)*Real.log x) := Real.exp_le_exp.mpr hl
    _ = x^(k-1) := by rw [Real.exp_nat_mul,Real.exp_log hx0]

/-- Isolation count as a fraction of all colorings. -/
theorem gridIsolated_fraction_ge {m b : ℕ} (hb : 0 < b) (S : Finset (Fin m))
    (hS : S.card ≤ b) (i : Fin m) (hi : i ∈ S) :
    Real.exp (-1) ≤
      (((Finset.univ : Finset (Fin m → Fin b)).filter
        (fun π => gridIsolated π S i)).card:ℝ)/(Fintype.card (Fin m → Fin b):ℝ) := by
  rw [gridIsolated_card S i hi,Fintype.card_pi_const,Fintype.card_fin]
  push_cast [Nat.cast_sub (by omega : 1 ≤ b)]
  rw [← mul_assoc,gridIsolation_fraction hb (Finset.card_pos.mpr ⟨i,hi⟩)
    (by simpa using Finset.card_le_univ S)]
  exact gridIsolation_fraction_ge_exp_neg_one hb (Finset.card_pos.mpr ⟨i,hi⟩) hS

/-- By summing the isolated coordinates and averaging, every subset of at
most b coordinates is captured up to the universal factor exp(-1). -/
theorem exp_neg_one_sum_abs_le_gridAverageMax {m b : ℕ} (hb : 0 < b)
    (S : Finset (Fin m)) (hS : S.card ≤ b) (z : Fin m → ℝ) :
    Real.exp (-1)*(∑ i ∈ S, |z i|) ≤ gridAverageMax (b := b) z := by
  classical
  let κ := Fin m → Fin b
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let D := (Fintype.card κ:ℝ)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α := κ)
  have H (π : κ) := isolated_sum_le_blockMaxSum π S z
  have hsum : (∑ π : κ, ∑ i ∈ S.filter (gridIsolated π S), |z i|) ≤
      ∑ π : κ, blockMaxSum π z := Finset.sum_le_sum fun π _ => H π
  have he : (∑ π : κ, ∑ i ∈ S.filter (gridIsolated π S), |z i|) =
        ∑ i ∈ S, |z i| *(((Finset.univ : Finset κ).filter (fun π => gridIsolated π S i)).card:ℝ) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he] at hsum
  have hcount (i : Fin m) (hi : i ∈ S) :
      Real.exp (-1)*D ≤ (((Finset.univ : Finset κ).filter
        (fun π => gridIsolated π S i)).card:ℝ) :=
    (le_div_iff₀ hD).mp (gridIsolated_fraction_ge hb S hS i hi)
  have H' : Real.exp (-1)*D*(∑ i ∈ S, |z i|) ≤ ∑ π : κ, blockMaxSum π z := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i hi => by
      rw [mul_comm (Real.exp (-1)*D)]
      exact mul_le_mul_of_nonneg_left (hcount i hi) (abs_nonneg _)).trans hsum
  -- Express the normalized sum with its positive denominator.
  unfold gridAverageMax
  change Real.exp (-1)*(∑ i ∈ S, |z i|) ≤ D⁻¹*(∑ π : κ, blockMaxSum π z)
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ hD).mpr
  calc
    _ = Real.exp (-1)*D*(∑ i ∈ S, |z i|) := by ring
    _ ≤ _ := H'

theorem gridAverageMax_comparison {m b : ℕ} (hb : 0 < b) (z : Fin m → ℝ) :
    Real.exp (-1)*gridTopSum b z ≤ gridAverageMax (b := b) z ∧
      gridAverageMax (b := b) z ≤ gridTopSum b z := by
  refine ⟨?_,gridAverageMax_le_gridTopSum hb z⟩
  obtain ⟨S,hS,he⟩ := gridTopSum_attained b z
  rw [he]
  exact exp_neg_one_sum_abs_le_gridAverageMax hb S hS z

#print axioms gridIsolation_fraction
#print axioms gridIsolation_fraction_ge_exp_neg_one
#print axioms gridIsolated_fraction_ge
#print axioms exp_neg_one_sum_abs_le_gridAverageMax
#print axioms gridAverageMax_comparison
end
end APSS
