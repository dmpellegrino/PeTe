import BHProgressions.ZZZZBlaschkeParameters
import BHProgressions.ZZZZBlaschkeMass
import BHProgressions.ZZZZBlaschkeNorm
import BHProgressions.ZZZZZBlaschkeHomogenize
/-! Theorem B(2), actual homogeneous MvPolynomial witnesses of arbitrarily
large degrees with two maximal coefficients and a strict BH violation. -/
open scoped BigOperators
namespace BHProgressions.BlaschkeMain
open BlaschkeParameters PolynomialBridge

noncomputable def witness (n : ℕ) :
    MvPolynomial (Option (Fin (dimension n))) ℂ :=
  BlaschkeHomogenize.poly (Fin (dimension n)) (width n) (dimension n)

theorem exponent_eq_q (n : ℕ) : exponent n = CoefficientNorm.q (degree n) := by
  unfold exponent CoefficientNorm.q CoefficientNorm.s
  ring

theorem exponent_eq_bh (n : ℕ) : exponent n = Witness.bhExponent (degree n) := rfl

theorem degree_positive (n : ℕ) (hn : 8 ≤ n) : 0 < degree n :=
  (width_pos n hn).trans_le (width_le_degree n hn)

theorem witness_homogeneous (n : ℕ) (hn : 8 ≤ n) :
    (witness n).IsHomogeneous (degree n) := by
  unfold witness
  rw [← sum_dimension_width n hn]
  exact BlaschkeHomogenize.poly_homogeneous (ι := Fin (dimension n))
    (width n) (dimension n)

theorem witness_bound (n : ℕ) (x : Option (Fin (dimension n)) → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖MvPolynomial.eval x (witness n)‖ ≤ 1 :=
  BlaschkeHomogenize.poly_bound (width n) (dimension n) x hx

theorem witness_qsum_gt_one (n : ℕ) (hn : 8 ≤ n) :
    1 < coefficientQSum (witness n) (Witness.bhExponent (degree n)) := by
  have hR := radius_pos n hn
  have hRh := radius_le_width n hn
  have hm := degree_positive n hn
  have hMass := BlaschkeMass.goodMass_lower (dimension n) (width n) (radius n) hR hRh
  have hMass' : 1-2*(dimension n:ℝ)/(radius n)^2 ≤
      ∑ α ∈ Blaschke.goodBox (dimension n) (width n) (radius n),
        (Blaschke.productCoeff α)^2 := by
    exact hMass
  have h := Blaschke.band_q_sum_lower (degree n) (dimension n) (width n) hm
    (radius n) hR.le hRh (1-2*(dimension n:ℝ)/(radius n)^2) hMass'
  rw [← exponent_eq_q n] at h
  change lower n ≤
    ∑ α ∈ Blaschke.bandSupport (Fin (dimension n)) (width n) (dimension n),
      ‖(Blaschke.bandCoeff (width n) (dimension n) α : ℂ)‖ ^ exponent n at h
  rw [← exponent_eq_bh n]
  unfold witness
  rw [BlaschkeHomogenize.coefficient_q_sum]
  apply (lower_gt_one n hn).trans_le
  simpa only [Complex.norm_real, Real.norm_eq_abs, Blaschke.bandSupport,
    BlaschkeHomogenize.activeBand] using h

theorem witness_coefficientSq_gt_one (n : ℕ) (hn : 8 ≤ n) :
    1 < coefficientNormSq (witness n) (Witness.bhExponent (degree n)) := by
  unfold coefficientNormSq
  apply Real.one_lt_rpow (witness_qsum_gt_one n hn)
  rw [← exponent_eq_bh]
  exact div_pos (by norm_num) (exponent_pos n hn)

theorem witness_support_nonempty (n : ℕ) (hn : 8 ≤ n) :
    (witness n).support.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hgt := witness_qsum_gt_one n hn
  rw [coefficientQSum, he, Finset.sum_empty] at hgt
  norm_num at hgt

theorem witness_two_maximal (n : ℕ) (hn : 8 ≤ n) :
    ∃ a ∈ (witness n).support, ∃ b ∈ (witness n).support, b ≠ a ∧
      ‖(witness n).coeff a‖ = ‖(witness n).coeff b‖ ∧
      ∀ j ∈ (witness n).support, ‖(witness n).coeff j‖ ≤ ‖(witness n).coeff a‖ := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (witness n).support
    (fun j => ‖(witness n).coeff j‖) (witness_support_nonempty n hn)
  obtain ⟨b, hb, hne, he⟩ := BlaschkeHomogenize.poly_coeff_competitor
    (width n) (dimension n) (dimension_ge_two n hn) (width_lt_dimension n hn) a ha
  exact ⟨a, ha, b, hb, hne, he.symm, hmax⟩

noncomputable def supNorm {ι : Type*} (P : MvPolynomial ι ℂ) : ℝ :=
  sSup (Set.range fun z : Polydisc ι => ‖evalOnPolydisc P z‖)

theorem witness_sup_bounds (n : ℕ) : 0 ≤ supNorm (witness n) ∧ supNorm (witness n) ≤ 1 := by
  let z : Polydisc (Option (Fin (dimension n))) := ⟨fun _ => 0, by simp⟩
  have hb : BddAbove (Set.range fun w : Polydisc (Option (Fin (dimension n))) =>
      ‖evalOnPolydisc (witness n) w‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact witness_bound n w.val w.property
  unfold supNorm
  constructor
  · exact (norm_nonneg _).trans (le_csSup hb ⟨z, rfl⟩)
  · apply csSup_le (show (Set.range fun w : Polydisc (Option (Fin (dimension n))) =>
      ‖evalOnPolydisc (witness n) w‖).Nonempty from ⟨_, z, rfl⟩)
    rintro _ ⟨w, rfl⟩
    exact witness_bound n w.val w.property

theorem witness_violation (n : ℕ) (hn : 8 ≤ n) :
    (supNorm (witness n))^2 <
      coefficientNormSq (witness n) (Witness.bhExponent (degree n)) := by
  have ⟨h0, h1⟩ := witness_sup_bounds n
  have hs : (supNorm (witness n))^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ h0 h1 2
  exact hs.trans_lt (witness_coefficientSq_gt_one n hn)

theorem arbitrarily_large_counterexample (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ 0 < m ∧
      ∃ d : ℕ, 2 ≤ Fintype.card (Option (Fin d)) ∧
      ∃ P : MvPolynomial (Option (Fin d)) ℂ,
        P.IsHomogeneous m ∧
        (supNorm P)^2 < coefficientNormSq P (Witness.bhExponent m) ∧
        ∃ a ∈ P.support, ∃ b ∈ P.support, b ≠ a ∧
          ‖P.coeff a‖ = ‖P.coeff b‖ ∧
          ∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖ := by
  obtain ⟨n, hn, hM⟩ := arbitrarily_large_degree M
  have hd : 2 ≤ Fintype.card (Option (Fin (dimension n))) := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact (dimension_ge_two n hn).trans (Nat.le_succ _)
  exact ⟨degree n, hM, degree_positive n hn, dimension n, hd, witness n,
    witness_homogeneous n hn, witness_violation n hn, witness_two_maximal n hn⟩

end BHProgressions.BlaschkeMain
#print axioms BHProgressions.BlaschkeMain.exponent_eq_q
#print axioms BHProgressions.BlaschkeMain.exponent_eq_bh
#print axioms BHProgressions.BlaschkeMain.degree_positive
#print axioms BHProgressions.BlaschkeMain.witness_homogeneous
#print axioms BHProgressions.BlaschkeMain.witness_bound
#print axioms BHProgressions.BlaschkeMain.witness_qsum_gt_one
#print axioms BHProgressions.BlaschkeMain.witness_coefficientSq_gt_one
#print axioms BHProgressions.BlaschkeMain.witness_support_nonempty
#print axioms BHProgressions.BlaschkeMain.witness_two_maximal
#print axioms BHProgressions.BlaschkeMain.witness_sup_bounds
#print axioms BHProgressions.BlaschkeMain.witness_violation
#print axioms BHProgressions.BlaschkeMain.arbitrarily_large_counterexample
