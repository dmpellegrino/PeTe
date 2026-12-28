import BHProgressions.ZZZThresholdMonotone

/-! The prescribed degree cutoff itself includes the lower bound m ≥ 3. -/
namespace BHProgressions.CutoffDegree
open DegreeTail ConcentrationTorus CoefficientNorm

theorem three_le_degree {N m : ℕ} (hN : 3 ≤ N)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ)) :
    3 ≤ m := by
  have hNcast : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hbase0 : 0 < 1+theta N := by linarith [theta_pos N hN]
  have hden : 0 < Real.log (1+theta N) := Real.log_pos (by linarith [theta_pos N hN])
  have hloglt : Real.log (1+theta N) < Real.log (N:ℝ) :=
    Real.log_lt_log hbase0 (by linarith [theta_lt_one N hN])
  let x := Real.log (N:ℝ) / Real.log (1+theta N)
  have hx : 1 < x := (lt_div_iff₀ hden).2 (by simpa only [one_mul] using hloglt)
  have hc : (1:ℝ) < (Int.ceil x : ℝ) := hx.trans_le (Int.le_ceil x)
  have hcZ : (1:ℤ) < Int.ceil x := by exact_mod_cast hc
  change Int.ceil x + 1 ≤ (m:ℤ) at hcut
  have hmZ : (3:ℤ) ≤ (m:ℤ) := by omega
  exact_mod_cast hmZ

/-- Rigidity in the complete numerical range of the stated cutoff. -/
theorem rigidity_prescribed {d m N : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hbox : Parseval.Bounded m S) (hk : 3 ≤ S.card) (hkN : S.card ≤ N)
    (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (hComp : (ConcentrationTorus.q S c)^2 ≤ coefficientSq m S c) :
    ∃ a ∈ S, MainReduction.progressionCenter S a ∧
      ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ :=
  ThresholdMonotone.rigidity_global S c (three_le_degree (hk.trans hkN) hcut)
    hbox hk hkN hnz hcut hComp

/-- Strict contractivity for progression-free supports at the stated cutoff. -/
theorem strict_contractivity_prescribed {d m N : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (hbox : Parseval.Bounded m S)
    (hk : 3 ≤ S.card) (hkN : S.card ≤ N) (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (hfree : ∀ a ∈ S, ¬ MainReduction.progressionCenter S a) :
    coefficientSq m S c < (ConcentrationTorus.q S c)^2 :=
  ThresholdMonotone.strict_contractivity_global S c (three_le_degree (hk.trans hkN) hcut)
    hbox hk hkN hnz hcut hfree

/-- Theorem B(1) with global support bound and precisely the stated degree cutoff. -/
theorem comparable_prescribed {d m N : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hbox : Parseval.Bounded m S) (hk : 2 ≤ S.card) (hkN : S.card ≤ N)
    (hN : 3 ≤ N) (hE : 0 < Deletion.energy S c)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (a b : Exponent d) (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a)
    (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖)
    (hcomp : ‖c a‖ ≤ Comparable.K N * ‖c b‖) :
    coefficientSq m S c ≤ (ConcentrationTorus.q S c)^2 :=
  ThresholdMonotone.comparable_global S c (three_le_degree hN hcut)
    hbox hk hkN hN hE hcut a b ha hb hne hmax hcomp

end BHProgressions.CutoffDegree
#print axioms BHProgressions.CutoffDegree.three_le_degree
#print axioms BHProgressions.CutoffDegree.rigidity_prescribed
#print axioms BHProgressions.CutoffDegree.strict_contractivity_prescribed
#print axioms BHProgressions.CutoffDegree.comparable_prescribed
