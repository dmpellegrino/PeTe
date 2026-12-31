import RosWeightedTransfer
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

def FitsY {K : Type} [NormedField K] (w : Fin n → ℝ) (D : ℝ) (N : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : (Fin n → K) →ₗ[K] (Fin N → K),
    ∀ x, a * Y p w x ≤ RosComplex.lp p (T x) ∧
      RosComplex.lp p (T x) ≤ a * D * Y p w x

/-- A factor two suffices for the lower dimension comparison. -/
theorem compare_XY {K : Type} [NormedField K] (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (x : Fin n → K) : X p w x ≤ Y p w x ∧ Y p w x ≤ 2*X p w x := by
  let A := RosComplex.lp p x
  let B := Real.sqrt (∑ i, (w i * ‖x i‖)^2)
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hp0 : 0 < p.toReal := by linarith
  have hsum : 0 ≤ ∑ i, (w i * ‖x i‖)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have he : B^p.toReal = (∑ i, (w i * ‖x i‖)^2)^(p.toReal/2) := by
    unfold B
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hsum, show (1/2:ℝ)*p.toReal = p.toReal/2 by ring]
  unfold X Y
  change max A B ≤ (A^p.toReal + (∑ i, (w i*‖x i‖)^2)^(p.toReal/2))^(1/p.toReal) ∧
    (A^p.toReal + (∑ i, (w i*‖x i‖)^2)^(p.toReal/2))^(1/p.toReal) ≤ 2*max A B
  rw [← he]
  have hAB : 0 ≤ A^p.toReal+B^p.toReal := add_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
  constructor
  · apply max_le
    · have h := Real.rpow_le_rpow (Real.rpow_nonneg hA p.toReal)
        (le_add_of_nonneg_right (Real.rpow_nonneg hB p.toReal)) (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul hA, show p.toReal*(1/p.toReal)=1 by field_simp, Real.rpow_one] at h
    · have h := Real.rpow_le_rpow (Real.rpow_nonneg hB p.toReal)
        (le_add_of_nonneg_left (Real.rpow_nonneg hA p.toReal)) (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul hB, show p.toReal*(1/p.toReal)=1 by field_simp, Real.rpow_one] at h
  · have h := Real.rpow_le_rpow hAB (Real.add_rpow_le_rpow_add hA hB (by linarith : 1 ≤ p.toReal))
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (add_nonneg hA hB),
      show p.toReal*(1/p.toReal)=1 by field_simp, Real.rpow_one] at h
    apply h.trans
    linarith [le_max_left A B, le_max_right A B]

theorem fits_X_of_Y {K : Type} [NormedField K] (hp : 2 < p.toReal) (w : Fin n → ℝ) {D : ℝ}
    (hD : 1 ≤ D) (hf : FitsY p (K:=K) w D N) : Fits p (K:=K) w (2*D) N := by
  obtain ⟨a,ha,T,hT⟩ := hf
  refine ⟨a,ha,T,?_⟩
  intro x
  obtain ⟨hxy,hyx⟩ := compare_XY p hp w x
  constructor
  · exact (mul_le_mul_of_nonneg_left hxy ha.le).trans (hT x).1
  · have h := mul_le_mul_of_nonneg_left hyx (mul_nonneg ha.le (by linarith : 0 ≤ D))
    refine (hT x).2.trans (h.trans_eq ?_)
    ring

/-- Complete lower estimate for both weighted norms, both fields, and D ≥ 1. -/
theorem theoremA_lower (hp : 2 < p.toReal) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n N : ℕ) (w : Fin n → ℝ) (D : ℝ),
      0 < n → 1 ≤ D → (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (Fits p (K:=ℝ) w D N ∨ Fits p (K:=ℂ) w D N ∨
       FitsY p (K:=ℝ) w D N ∨ FitsY p (K:=ℂ) w D N) →
        F p w D ≤ K*(N:ℝ) := by
  obtain ⟨K,hK,hl⟩ := theoremA_lower_X p hp
  let C : ℝ := (2:ℝ)^(2*p.toReal)
  have hC : 0 < C := Real.rpow_pos_of_pos (by norm_num) _
  have hC1 : 1 ≤ C := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨C*K, by positivity, ?_⟩
  intro n N w D hn hD hw hw' hm hf
  have direct (h : Fits p (K:=ℝ) w D N ∨ Fits p (K:=ℂ) w D N) :
      F p w D ≤ C*K*N := by
    apply (hl n N w D hn hD hw hw' hm h).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
  have viaY (h : Fits p (K:=ℝ) w (2*D) N ∨ Fits p (K:=ℂ) w (2*D) N) :
      F p w D ≤ C*K*N := by
    have hF := F_double p hp w hw (show 0 < D by linarith)
    change F p w D ≤ C*F p w (2*D) at hF
    refine hF.trans ((mul_le_mul_of_nonneg_left (hl n N w (2*D) hn (by linarith) hw hw' hm h) hC.le).trans_eq ?_)
    ring
  rcases hf with hr | hc | hyr | hyc
  · exact direct (.inl hr)
  · exact direct (.inr hc)
  · exact viaY (.inl (fits_X_of_Y p hp w hD hyr))
  · exact viaY (.inr (fits_X_of_Y p hp w hD hyc))

#print axioms compare_XY
#print axioms fits_X_of_Y
#print axioms theoremA_lower
end
end RosWeighted
