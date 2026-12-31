import CyclicBH_V08

/-! Homogeneous Bohr estimates: only frequencies of interaction order exactly
d contribute. The lower bound uses the optimal uniform BH constant and the
actual cardinality of the homogeneous layer. -/

namespace CyclicBH
open Finset

theorem cyclicInteractionOptimal (q : ℕ) [NeZero q] {n d : ℕ}
    (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      optimalUniformBH q d * ‖f‖ := by
  have hp : 0 < 2*(d : ℝ)/(d+1) := by positivity
  by_cases h : f = 0
  · subst f
    simp [fourier, Real.zero_rpow hp.ne']; rw [Real.zero_rpow (by positivity)]
  have hh := (optimalUniformBH_admissible q hd).2 n (fourier (cyc q) f) hs ‖f‖
    (norm_pos_iff.mpr h)
    (fun z => by
      rw [fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
        (fun a b => by unfold cyc; rw [mul_comm a b]) f z]
      exact norm_le_pi_norm f z)
  have hnn : 0 ≤ optimalUniformBH q d * ‖f‖ :=
    mul_nonneg (by linarith [(optimalUniformBH_bounds q hd).1]) (norm_nonneg _)
  exact (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    hh (inv_pos.mpr hp).le).trans_eq (Real.rpow_rpow_inv hnn hp.ne')

def homogeneousFrequencyLayer (q n d : ℕ) [NeZero q] :
    Finset (Fin n → ZMod q) :=
  univ.filter fun p => (supp p).card = d

theorem homogeneousL1Optimal (q : ℕ) [NeZero q] {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d) :
    (∑ p, ‖fourier (cyc q) f p‖) ≤
      (optimalUniformBH q d * ‖f‖) *
        ((homogeneousFrequencyLayer q n d).card : ℝ) ^
          (2 * (d : ℝ) / (d - 1))⁻¹ := by
  classical
  let L := homogeneousFrequencyLayer q n d
  let a : (Fin n → ZMod q) → ℝ := fun p => ‖fourier (cyc q) f p‖
  have ha : ∀ i, 0 ≤ a i := fun _ => norm_nonneg _
  have hz : ∀ p, p ∉ L → a p = 0 := by
    intro p hp
    have h : fourier (cyc q) f p = 0 := by
      by_contra hn
      exact hp (mem_filter.mpr ⟨mem_univ _, hs p hn⟩)
    simp [a, h]
  have he : (∑ p ∈ L, a p) = ∑ p, a p :=
    sum_subset (subset_univ _) (fun p _ h => hz p h)
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg L (f := a) (g := fun _ => 1)
    (bhDualConjugate hd) (fun i _ => ha i) (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, sum_const, nsmul_eq_mul, mul_one, one_div] at h
  rw [he] at h
  have hsum : (∑ p ∈ L, a p ^ (2*(d : ℝ)/(d+1))) ≤
      ∑ p, a p ^ (2*(d : ℝ)/(d+1)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Real.rpow_nonneg (ha i) _)
  have hp : 0 < 2 * (d : ℝ) / (d+1) := by positivity
  have hb := cyclicInteractionOptimal q (by omega : 0 < d) f (fun p h => le_of_eq (hs p h))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
  exact (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (ha i) _)
    hsum (inv_pos.mpr hp).le).trans hb

theorem homogeneousRadialOptimal (q : ℕ) [NeZero q] {n d : ℕ} (hd : 2 ≤ d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d)
    (r : ℝ) (hr : 0 ≤ r) :
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) ≤
      (optimalUniformBH q d *
        ((homogeneousFrequencyLayer q n d).card : ℝ) ^
          (2 * (d : ℝ) / (d - 1))⁻¹ * r ^ d) * ‖f‖ := by
  have he : (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) =
      (∑ p, ‖fourier (cyc q) f p‖) * r ^ d := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    by_cases h : fourier (cyc q) f p = 0
    · simp [h]
    · rw [hs p h]
  rw [he]
  calc
    _ ≤ ((optimalUniformBH q d * ‖f‖) *
      ((homogeneousFrequencyLayer q n d).card : ℝ) ^
        (2 * (d : ℝ) / (d - 1))⁻¹) * r ^ d :=
        mul_le_mul_of_nonneg_right (homogeneousL1Optimal q hd f hs) (by positivity)
    _ = _ := by ring

/-- Admissible homogeneous Bohr radii are restricted to the interval [0,1]. -/
def homogeneousBohrAdmissible (q n d : ℕ) [NeZero q] (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ∀ (f : (Fin n → ZMod q) → ℂ),
    (∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d) →
    (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) ≤ ‖f‖

noncomputable def homogeneousBohrRadius (q n d : ℕ) [NeZero q] : ℝ :=
  sSup {r | homogeneousBohrAdmissible q n d r}

theorem homogeneousBohrCriterion (q n d : ℕ) [NeZero q] (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsmall : optimalUniformBH q d *
      ((homogeneousFrequencyLayer q n d).card : ℝ) ^
        (2 * (d : ℝ) / (d - 1))⁻¹ * r ^ d ≤ 1) :
    homogeneousBohrAdmissible q n d r := by
  refine ⟨hr, hr1, fun f hf => ?_⟩
  exact (homogeneousRadialOptimal q hd f hf r hr).trans (by
    simpa using mul_le_mul_of_nonneg_right hsmall (norm_nonneg f))

theorem homogeneousBohrRadius_of_criterion (q n d : ℕ) [NeZero q] (hd : 2 ≤ d)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsmall : optimalUniformBH q d *
      ((homogeneousFrequencyLayer q n d).card : ℝ) ^
        (2 * (d : ℝ) / (d - 1))⁻¹ * r ^ d ≤ 1) :
    r ≤ homogeneousBohrRadius q n d := by
  exact le_csSup ⟨1, fun s hs => hs.2.1⟩ (homogeneousBohrCriterion q n d hd hr hr1 hsmall)

/-- The exact-layer Hölder estimate includes degree one, where the dual
exponent is interpreted as infinity and its reciprocal as zero. -/
theorem homogeneousL1Optimal_all (q : ℕ) [NeZero q] {n d : ℕ} (hd : 0 < d)
    (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card = d) :
    (∑ p, ‖fourier (cyc q) f p‖) ≤
      (optimalUniformBH q d * ‖f‖) *
        ((homogeneousFrequencyLayer q n d).card : ℝ) ^
          (((d : ℝ) - 1) / (2 * d)) := by
  by_cases h : 2 ≤ d
  · have hh : (2 : ℝ) ≤ d := by exact_mod_cast h
    have hpos : 0 < (d : ℝ) := by positivity
    have he : (2 * (d : ℝ) / (d - 1))⁻¹ = ((d : ℝ)-1)/(2*d) := by
      field_simp
    rw [← he]
    exact homogeneousL1Optimal q h f hs
  · have he : d = 1 := by omega
    subst d
    have H := cyclicInteractionOptimal q (by decide : 0 < (1 : ℕ)) f
      (fun p hp => le_of_eq (hs p hp))
    norm_num at H ⊢
    exact H

/-- The left-hand bound of Theorem 6.2, before evaluating the cardinality
of the homogeneous layer by the binomial formula. -/
theorem homogeneousBohrLower (q n d : ℕ) [NeZero q] (hd : 0 < d)
    (hcard : 0 < (homogeneousFrequencyLayer q n d).card) :
    (optimalUniformBH q d) ^ (-(d : ℝ)⁻¹) *
      ((homogeneousFrequencyLayer q n d).card : ℝ) ^
        (-((d : ℝ) - 1)/(2 * (d : ℝ)^2)) ≤ homogeneousBohrRadius q n d := by
  let B := optimalUniformBH q d
  let N : ℝ := (homogeneousFrequencyLayer q n d).card
  let β := ((d : ℝ) - 1) / (2 * d)
  let A := B * N ^ β
  let r := A ^ (-(d : ℝ)⁻¹)
  have hd' : 0 < (d : ℝ) := by positivity
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hB : 1 ≤ B := (optimalUniformBH_bounds q hd).1
  have hNnat : 1 ≤ (homogeneousFrequencyLayer q n d).card := hcard
  have hN : 1 ≤ N := by unfold N; exact_mod_cast hNnat
  have hβ : 0 ≤ β := by unfold β; positivity
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hN hβ)
  have hAp : 0 < A := by linarith
  have hr : 0 ≤ r := Real.rpow_nonneg hAp.le _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (neg_nonpos.mpr (inv_nonneg.mpr hd'.le))
  have hpow : r ^ d = A⁻¹ := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAp.le]
    have hmul : -((d : ℝ)⁻¹) * (d : ℝ) = -1 := by field_simp
    rw [hmul, Real.rpow_neg_one]
  have hrad : homogeneousBohrAdmissible q n d r := by
    refine ⟨hr, hr1, fun f hs => ?_⟩
    have he : (∑ p, ‖fourier (cyc q) f p‖ * r ^ (supp p).card) =
        (∑ p, ‖fourier (cyc q) f p‖) * r ^ d := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases h : fourier (cyc q) f p = 0
      · simp [h]
      · rw [hs p h]
    rw [he]
    calc
      _ ≤ (B * ‖f‖ * N ^ β) * r ^ d :=
        mul_le_mul_of_nonneg_right (homogeneousL1Optimal_all q hd f hs) (by positivity)
      _ = (A * r ^ d) * ‖f‖ := by unfold A; ring
      _ = _ := by rw [hpow, mul_inv_cancel₀ hAp.ne', one_mul]
  have hradius : r ≤ homogeneousBohrRadius q n d :=
    le_csSup ⟨1, fun s hs => hs.2.1⟩ hrad
  have hform : r = B ^ (-(d : ℝ)⁻¹) * N ^
      (-((d : ℝ)-1)/(2 * (d : ℝ)^2)) := by
    unfold r A
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith : 0 ≤ N)]
    congr 2
    unfold β
    field_simp
  rw [hform] at hradius
  exact hradius

end CyclicBH

#print axioms CyclicBH.cyclicInteractionOptimal
#print axioms CyclicBH.homogeneousL1Optimal
#print axioms CyclicBH.homogeneousRadialOptimal
#print axioms CyclicBH.homogeneousBohrCriterion
#print axioms CyclicBH.homogeneousBohrRadius_of_criterion

#print axioms CyclicBH.homogeneousL1Optimal_all
#print axioms CyclicBH.homogeneousBohrLower
