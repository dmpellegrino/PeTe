import BHProgressions.ZZDegreeTail
import BHProgressions.ZZCoefficientNorm
import BHProgressions.MainReduction

/-! The coefficient-comparability clause of Theorem B(1), with the cutoff
at the actual support cardinality and at least three nonzero terms. -/
namespace BHProgressions.Comparable
open ConcentrationTorus CoefficientNorm

noncomputable def K (N : ℕ) : ℝ :=
  4 * Real.rpow ((N-1:ℕ):ℝ) (3/2)

theorem K_nonneg (N : ℕ) : 0 ≤ K N := by
  unfold K
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)

theorem K_sq (N : ℕ) : (K N)^2 = 16 * (((N-1:ℕ):ℝ)^3) := by
  let J : ℝ := ((N-1:ℕ):ℝ)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hpow : (Real.rpow J (3/2))^2 = J^3 := by
    calc
      _ = Real.rpow J ((3/2:ℝ)*2) := (Real.rpow_mul_natCast hJ (3/2) 2).symm
      _ = Real.rpow J (3:ℝ) := by norm_num
      _ = J^3 := Real.rpow_natCast J 3
  change (4*Real.rpow J (3/2))^2 = 16*J^3
  rw [mul_pow, hpow]
  norm_num

theorem comparable_normalized {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hN : 3 ≤ S.card) (hE : Deletion.energy S c = 1)
    (hcut : Int.ceil (Real.log (S.card:ℝ) /
      Real.log (1+DegreeTail.theta S.card)) + 1 ≤ (m:ℤ))
    (a b : Exponent d) (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a)
    (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖)
    (hcomp : ‖c a‖ ≤ K S.card * ‖c b‖) :
    coefficientSq m S c ≤ (ConcentrationTorus.q S c)^2 := by
  by_contra! hbad
  have hm0 : 0 < m := by omega
  have hDef := hbad.le.trans (coefficientSq_unit_energy m hm0 S c hE)
  have htail := DegreeTail.small_tail S c hm0 hbox hN hE hcut hDef a hmax
  have hEm : MainReduction.energy S c = 1 := hE
  have hsplit := MainReduction.energy_split S c ha
  rw [hEm] at hsplit
  have hbsq := MainReduction.coefficient_sq_le_tail S c hb hne
  have hbMass : ‖c b‖^2 ≤ 1-‖c a‖^2 := by linarith
  have ht : 1-‖c a‖^2 < 1/((K S.card)^2+1) := by
    rw [K_sq]
    exact htail
  have hsep := Threshold.coefficient_separation ‖c a‖ ‖c b‖ (1-‖c a‖^2)
    (K S.card) (norm_nonneg _) (norm_nonneg _) (K_nonneg _)
    (by ring) hbMass ht
  exact (not_lt_of_ge hcomp) hsep

theorem comparable {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hN : 3 ≤ S.card) (hE : 0 < Deletion.energy S c)
    (hcut : Int.ceil (Real.log (S.card:ℝ) /
      Real.log (1+DegreeTail.theta S.card)) + 1 ≤ (m:ℤ))
    (a b : Exponent d) (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a)
    (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖)
    (hcomp : ‖c a‖ ≤ K S.card * ‖c b‖) :
    coefficientSq m S c ≤ (ConcentrationTorus.q S c)^2 := by
  by_contra! hbad
  have hm0 : 0 < m := by omega
  let f := normalized S c
  have hfMax : ∀ j ∈ S, ‖f j‖ ≤ ‖f a‖ := by
    intro j hj
    change ‖normalizationScalar S c * c j‖ ≤ ‖normalizationScalar S c * c a‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax j hj) (norm_nonneg _)
  have hfComp : ‖f a‖ ≤ K S.card * ‖f b‖ := by
    change ‖normalizationScalar S c * c a‖ ≤ K S.card * ‖normalizationScalar S c * c b‖
    rw [norm_mul, norm_mul]
    have h := mul_le_mul_of_nonneg_left hcomp (norm_nonneg (normalizationScalar S c))
    nlinarith
  have hbad' : (ConcentrationTorus.q S f)^2 < coefficientSq m S f :=
    (normalized_violation_iff m hm0 S c TorusNorm.torusChi TorusNorm.torusChi_unit hE).2 hbad
  exact (not_lt_of_ge (comparable_normalized S f hm hbox hN
    (normalized_energy S c hE) hcut a b ha hb hne hfMax hfComp)) hbad'

end BHProgressions.Comparable
#print axioms BHProgressions.Comparable.K_nonneg
#print axioms BHProgressions.Comparable.K_sq
#print axioms BHProgressions.Comparable.comparable_normalized
#print axioms BHProgressions.Comparable.comparable
