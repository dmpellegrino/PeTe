import CyclicBH_V07

/-!
A weighted majorant consequence of the dimension-free cyclic BH estimate.
This is a step toward Bohr estimates, not the sharp Bohr-radius statement.
-/

namespace CyclicBH
open Finset

/-- Hölder conjugacy of the BH exponent and its dual for d ≥ 2. -/
lemma bhDualConjugate {d : ℕ} (hd : 2 ≤ d) :
    Real.HolderConjugate (2 * (d : ℝ) / (d + 1)) (2 * (d : ℝ) / (d - 1)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.holderConjugate_iff]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · field_simp
    linarith

variable (q : ℕ) [NeZero q]

/-- A weighted Fourier majorant, with the dual exponent 2d/(d-1). -/
theorem cyclicWeightedMajorant {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d)
    (w : (Fin n → ZMod q) → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ p, ‖fourier (cyc q) f p‖ * w p) ≤
      (bound q q d * ‖f‖) *
        (∑ p, w p ^ (2 * (d : ℝ) / (d - 1))) ^ (2 * (d : ℝ) / (d - 1))⁻¹ := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (f := fun p => ‖fourier (cyc q) f p‖) (g := w)
    (bhDualConjugate hd) (fun p _ => norm_nonneg _) (fun p _ => hw p)
  simp only [one_div] at h
  exact h.trans (mul_le_mul_of_nonneg_right (cyclicInteraction q (by omega) f hs)
    (Real.rpow_nonneg (sum_nonneg fun p _ => Real.rpow_nonneg (hw p) _) _))

/-- A radial majorant for the nonconstant Fourier coefficients. -/
theorem cyclicRadialMajorant {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d)
    (r : ℝ) (hr : 0 ≤ r) :
    (∑ p, ‖fourier (cyc q) f p‖ * (if p = 0 then 0 else r ^ (supp p).card)) ≤
      (bound q q d * ‖f‖) *
        (∑ p : (Fin n → ZMod q), (if p = 0 then 0 else r ^ (supp p).card) ^
          (2 * (d : ℝ) / (d - 1))) ^ (2 * (d : ℝ) / (d - 1))⁻¹ := by
  classical
  apply cyclicWeightedMajorant q hd f hs
  intro p
  split_ifs <;> positivity

/-- A sufficient radial criterion for a Bohr inequality on mean-zero functions.
The criterion is stated as a finite sum; no sharp asymptotic radius is asserted. -/
theorem cyclicRadialCriterion {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d)
    (hz : fourier (cyc q) f 0 = 0)
    (r : ℝ) (hr : 0 ≤ r)
    (hsmall : bound q q d *
        (∑ p : (Fin n → ZMod q), (if p = 0 then 0 else r ^ (supp p).card) ^
          (2 * (d : ℝ) / (d - 1))) ^ (2 * (d : ℝ) / (d - 1))⁻¹ ≤ 1) :
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) ≤ ‖f‖ := by
  classical
  have he : (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) =
      ∑ p, ‖fourier (cyc q) f p‖ * (if p = 0 then 0 else r ^ (supp p).card) := by
    apply sum_congr rfl
    intro p _
    by_cases hp : p = 0
    · subst p
      simp [hz]
    · simp [hp]
  rw [he]
  refine (cyclicRadialMajorant q hd f hs r hr).trans ?_
  calc
    _ = (bound q q d *
      (∑ p : (Fin n → ZMod q), (if p = 0 then 0 else r ^ (supp p).card) ^
        (2 * (d : ℝ) / (d - 1))) ^ (2 * (d : ℝ) / (d - 1))⁻¹) * ‖f‖ := by ring
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    _ = _ := one_mul _

/-- An explicit sufficient radius for the mean-zero inequality, obtained by
bounding every nonconstant radial weight by r. This estimate is not optimal. -/
theorem cyclicExplicitRadialBound {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d)
    (hz : fourier (cyc q) f 0 = 0)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsmall : bound q q d * (((q : ℝ) ^ n) ^
      (2 * (d : ℝ) / (d - 1))⁻¹) * r ≤ 1) :
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) ≤ ‖f‖ := by
  classical
  let s : ℝ := 2 * (d : ℝ) / (d - 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hspos : 0 < s := by
    unfold s
    apply div_pos (by positivity)
    linarith
  let w : (Fin n → ZMod q) → ℝ := fun p => if p = 0 then 0 else r ^ (supp p).card
  have hw (p : Fin n → ZMod q) : 0 ≤ w p := by
    unfold w
    split_ifs <;> positivity
  have hwle (p : Fin n → ZMod q) : w p ≤ r := by
    unfold w
    split_ifs with hp
    · exact hr
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
      have hcard : 0 < (supp p).card := card_pos.mpr ⟨j, by
        exact mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
      rw [hk, pow_succ']
      exact mul_le_of_le_one_right hr (pow_le_one₀ hr hr1)
  have hsum : (∑ p, w p ^ s) ≤ ((q : ℝ) ^ n) * r ^ s := by
    calc
      _ ≤ ∑ _p : (Fin n → ZMod q), r ^ s :=
        sum_le_sum fun p _ => Real.rpow_le_rpow (hw p) (hwle p) hspos.le
      _ = _ := by simp [ZMod.card, Nat.cast_pow, nsmul_eq_mul]
  apply cyclicRadialCriterion q hd f hs hz r hr
  change bound q q d * (∑ p, w p ^ s) ^ s⁻¹ ≤ 1
  calc
    _ ≤ bound q q d * (((q : ℝ) ^ n) * r ^ s) ^ s⁻¹ :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sum_nonneg fun p _ => Real.rpow_nonneg (hw p) _) hsum
          (inv_nonneg.mpr hspos.le)) (by unfold bound; positivity)
    _ = bound q q d * ((q : ℝ) ^ n) ^ s⁻¹ * r := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr _),
        Real.rpow_rpow_inv hr hspos.ne']
      ring
    _ ≤ 1 := hsmall


end CyclicBH

#print axioms CyclicBH.bhDualConjugate
#print axioms CyclicBH.cyclicWeightedMajorant
#print axioms CyclicBH.cyclicRadialMajorant
#print axioms CyclicBH.cyclicRadialCriterion

#print axioms CyclicBH.cyclicExplicitRadialBound
