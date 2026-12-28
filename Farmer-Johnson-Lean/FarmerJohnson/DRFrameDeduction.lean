import FarmerJohnson.FiniteWeakDuality
import FarmerJohnson.SmoothL1Failure
import Mathlib.Analysis.MeanInequalitiesPow

/-! A finite probability frame is the only geometric input needed for
the Dvoretzky--Rogers conclusion. Strong first moments and uniform
weak second moments imply failure at every finite exponent. -/
noncomputable section
open scoped BigOperators ENNReal
namespace FarmerJohnson.DR
open LinearRecovery Summing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A probability-weighted frame of effective dimension d, with
universal pointwise and second-moment weak bounds b*d. -/
def Frame (d b : ℝ) : Prop :=
  ∃ k : ℕ, ∃ w : Fin k → ℝ, ∃ x : Fin k → X,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ d ≤ ∑ i, w i * ‖x i‖ ∧
    (∀ L : X →L[ℝ] ℝ, ‖L‖ ≤ 1 →
      (∀ i, |L (x i)| ≤ b*d) ∧ (∑ i, w i * |L (x i)|^2) ≤ b*d)

theorem weighted_vector_rpow {k : ℕ} (x : Fin k → X) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℝ) (hp : 0 < p) (i : Fin k) :
    ‖(w i)^(1/p:ℝ) • x i‖^p = w i * ‖x i‖^p := by
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (hw i) _),
    Real.mul_rpow (Real.rpow_nonneg (hw i) _) (norm_nonneg _),
    ← Real.rpow_mul (hw i),one_div_mul_cancel hp.ne',Real.rpow_one]

theorem frame_implies_bound (d b p C : ℝ) (hd : 0 < d) (hb : 0 < b) (hp : 2 ≤ p)
    (hC : 0 ≤ C) (hf : Frame (X := X) d b)
    (ha : LinearAdmissible (ContinuousLinearMap.id ℝ X) p C) :
    d ≤ C^p * b^(p-1) := by
  obtain ⟨k,w,x,hw,hw1,hstrong,hweak⟩ := hf
  let y : Fin k → X := fun i => (w i)^(1/p:ℝ) • x i
  have hp' : 0 < p := by linarith
  have hbd : 0 < b*d := mul_pos hb hd
  have hsumN : d^p ≤ ∑ i, ‖y i‖^p := by
    simp only [y,weighted_vector_rpow x w hw p hp']
    exact (Real.rpow_le_rpow hd.le hstrong hp'.le).trans
      (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun i => ‖x i‖)
        (fun i _ => hw i) hw1 (fun _ _ => norm_nonneg _) (by linarith))
  have hweakN : ∀ L : X →L[ℝ] ℝ, ‖L‖ ≤ 1 → ∑ i, |L (y i)|^p ≤ (b*d)^(p-1) := by
    intro L hL
    obtain ⟨hpoint,hsecond⟩ := hweak L hL
    calc
      _ = ∑ i, w i * |L (x i)|^p := by
        apply Finset.sum_congr rfl
        intro i hi
        simpa only [y,map_smul,Real.norm_eq_abs] using
          weighted_vector_rpow (fun j => L (x j)) w hw p hp' i
      _ ≤ ∑ i, (b*d)^(p-2) * (w i * |L (x i)|^2) := by
        apply Finset.sum_le_sum
        intro i hi
        have H : |L (x i)|^p = |L (x i)|^2 * |L (x i)|^(p-2) := by
          by_cases hzero : L (x i) = 0
          · simp [hzero,Real.zero_rpow hp'.ne']
          · rw [← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hzero)]
            ring_nf
        rw [H]
        calc
          _ ≤ w i * (|L (x i)|^2 * (b*d)^(p-2)) := by
            apply mul_le_mul_of_nonneg_left _ (hw i)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg _) (hpoint i) (by linarith)) (sq_nonneg _)
          _ = _ := by ring
      _ = (b*d)^(p-2) * ∑ i, w i * |L (x i)|^2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (b*d)^(p-2) * (b*d) :=
        mul_le_mul_of_nonneg_left hsecond (Real.rpow_nonneg hbd.le _)
      _ = (b*d)^(p-1) := by
        calc
          _ = (b*d)^(p-2) * (b*d)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hbd]; ring_nf
  have hW : weakNorm y p ≤ ((b*d)^(p-1))^(1/p:ℝ) := by
    unfold weakNorm
    apply csSup_le
    · exact ⟨_,⟨⟨0,by simp⟩,rfl⟩⟩
    · rintro _ ⟨L,rfl⟩
      exact Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
        (hweakN L.val L.property) (by positivity)
  have hN : d ≤ linearNumerator (ContinuousLinearMap.id ℝ X) y p := by
    unfold linearNumerator
    simp only [ContinuousLinearMap.id_apply]
    have H := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hsumN (by positivity : 0 ≤ 1/p)
    rwa [← Real.rpow_mul hd.le,mul_one_div_cancel hp'.ne',Real.rpow_one] at H
  have H : d ≤ C * ((b*d)^(p-1))^(1/p:ℝ) :=
    hN.trans ((ha k y).trans (mul_le_mul_of_nonneg_left hW hC))
  have Hpow := Real.rpow_le_rpow hd.le H hp'.le
  rw [Real.mul_rpow hC (Real.rpow_nonneg (Real.rpow_nonneg hbd.le _) _),
    ← Real.rpow_mul (Real.rpow_nonneg hbd.le _),one_div_mul_cancel hp'.ne',
    Real.rpow_one,Real.mul_rpow hb.le hd.le] at Hpow
  have hdP : d^p = d^(p-1) * d := by
    calc
      _ = d^(p-1) * d^(1:ℝ) := by rw [← Real.rpow_add hd]; ring_nf
      _ = _ := by rw [Real.rpow_one]
  rw [hdP] at Hpow
  apply (mul_le_mul_left (Real.rpow_pos_of_pos hd (p-1))).mp
  calc
    d^(p-1)*d ≤ C^p * (b^(p-1)*d^(p-1)) := Hpow
    _ = d^(p-1)*(C^p*b^(p-1)) := by ring

theorem id_linearPiExtended_top_of_frames (b : ℝ) (hb : 0 < b)
    (hf : ∀ n : ℕ, 0 < n → Frame (X := X) n b) (p : ℝ) (hp : 1 ≤ p) :
    linearPiExtended (ContinuousLinearMap.id ℝ X) p = ⊤ := by
  have H2 (q : ℝ) (hq : 2 ≤ q) : linearPiExtended (ContinuousLinearMap.id ℝ X) q = ⊤ := by
    apply top_unique
    apply le_sInf
    rintro _ ⟨C,rfl⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (C.val^q * b^(q-1))
    have hn0 : 0 < n := by
      have H : 0 ≤ C.val^q * b^(q-1) :=
        mul_nonneg (Real.rpow_nonneg C.property.1 _) (Real.rpow_nonneg hb.le _)
      exact_mod_cast (H.trans_lt hn)
    exact ((not_lt_of_ge
      (frame_implies_bound n b q C.val (by exact_mod_cast hn0) hb hq C.property.1
        (hf n hn0) C.property.2)) hn).elim
  by_cases h2 : 2 ≤ p
  · exact H2 p h2
  · rw [← piLExtended_eq_linearPiExtended _ p hp]
    apply top_unique
    have H := piLExtended_exponent_mono (ContinuousLinearMap.id ℝ X) p 2
      (by linarith) (by linarith)
    rwa [piLExtended_eq_linearPiExtended _ 2 (by norm_num),H2 2 le_rfl] at H

#print axioms FarmerJohnson.DR.weighted_vector_rpow
#print axioms FarmerJohnson.DR.frame_implies_bound
#print axioms FarmerJohnson.DR.id_linearPiExtended_top_of_frames
end FarmerJohnson.DR
