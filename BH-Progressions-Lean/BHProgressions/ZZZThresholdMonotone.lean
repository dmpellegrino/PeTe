import BHProgressions.ZZZComparable
import BHProgressions.ZZZMainTorus

/-! Uniformization of the manuscript's explicit cutoff for a prescribed
upper bound N on the number of nonzero terms. -/
namespace BHProgressions.ThresholdMonotone
open DegreeTail ConcentrationTorus CoefficientNorm

/-- The concentration constant is monotone in the cardinality bound. -/
theorem C_mono {k N : ℕ} (hkN : k ≤ N) : C k ≤ C N := by
  have hcast : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast hkN
  have hsub : ((k-1:ℕ):ℝ) ≤ ((N-1:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hkN 1
  unfold C
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcast (by norm_num)) hsub
    (by positivity) (by positivity)

/-- The permitted residual mass decreases with the cardinality bound. -/
theorem kappa_anti {k N : ℕ} (hkN : k ≤ N) : kappa N ≤ kappa k := by
  have hsub : ((k-1:ℕ):ℝ) ≤ ((N-1:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hkN 1
  have hpow := pow_le_pow_left₀ (show 0 ≤ ((k-1:ℕ):ℝ) by positivity) hsub 3
  unfold kappa
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem ratio_anti {k N : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) :
    kappa N / C N ≤ kappa k / C k := by
  have hNp := C_pos N (hk.trans hkN)
  calc
    _ ≤ kappa k / C N := div_le_div_of_nonneg_right (kappa_anti hkN) hNp.le
    _ ≤ _ := div_le_div_of_nonneg_left (kappa_pos k).le (C_pos k hk) (C_mono hkN)

/-- The positive, subunit deficit threshold is antitone on cardinalities ≥3. -/
theorem theta_anti {k N : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) : theta N ≤ theta k := by
  have hx0 : 0 ≤ kappa k / C k := (div_pos (kappa_pos k) (C_pos k hk)).le
  have hx1 : kappa k / C k ≤ 1 := (div_le_iff₀ (C_pos k hk)).2 (by
    simpa using (kappa_lt_C k hk).le)
  have hN0 : 0 ≤ kappa N / C N := (div_pos (kappa_pos N) (C_pos N (hk.trans hkN))).le
  have he : (2:ℕ)^(k-2) ≤ (2:ℕ)^(N-2) :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.sub_le_sub_right hkN 2)
  unfold theta
  calc
    _ ≤ (kappa k / C k)^((2:ℕ)^(N-2)) := pow_le_pow_left₀ hN0 (ratio_anti hk hkN) _
    _ ≤ _ := pow_le_pow_of_le_one hx0 hx1 he

/-- The ceiling of the logarithmic cutoff is monotone. -/
theorem cutoff_mono {k N : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) :
    Int.ceil (Real.log (k:ℝ) / Real.log (1+theta k)) + 1 ≤
    Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 := by
  have hN : 3 ≤ N := hk.trans hkN
  have hk0 : (0:ℝ) < (k:ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by
    have : 1 ≤ k := by omega
    exact_mod_cast this
  have hcast : (k:ℝ) ≤ (N:ℝ) := by exact_mod_cast hkN
  have hden : 0 < Real.log (1+theta N) :=
    Real.log_pos (by linarith [theta_pos N hN])
  have hdenOrder : Real.log (1+theta N) ≤ Real.log (1+theta k) := by
    apply Real.log_le_log (by linarith [theta_pos N hN])
    linarith [theta_anti hk hkN]
  have hratio : Real.log (k:ℝ) / Real.log (1+theta k) ≤
      Real.log (N:ℝ) / Real.log (1+theta N) := by
    calc
      _ ≤ Real.log (k:ℝ) / Real.log (1+theta N) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hk1) hden hdenOrder
      _ ≤ _ := div_le_div_of_nonneg_right (Real.log_le_log hk0 hcast) hden.le
  have hc := Int.ceil_mono hratio
  omega

/-- A single prescribed cutoff applies to every support with cardinality
at least three and at most N. -/
theorem cutoff_of_le {k N m : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ)) :
    Int.ceil (Real.log (k:ℝ) / Real.log (1+theta k)) + 1 ≤ (m:ℤ) :=
  (cutoff_mono hk hkN).trans hcut

/-- Rigidity at the single cutoff for the prescribed upper bound N. -/
theorem rigidity_global {d m N : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S) (hk : 3 ≤ S.card) (hkN : S.card ≤ N)
    (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (hComp : (ConcentrationTorus.q S c)^2 ≤ coefficientSq m S c) :
    ∃ a ∈ S, MainReduction.progressionCenter S a ∧
      ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ :=
  MainTorus.rigidity S c hm hbox hk hnz (cutoff_of_le hk hkN hcut) hComp

/-- Strict contractivity for progression-free supports at the prescribed cutoff. -/
theorem strict_contractivity_global {d m N : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hk : 3 ≤ S.card) (hkN : S.card ≤ N) (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (hfree : ∀ a ∈ S, ¬ MainReduction.progressionCenter S a) :
    coefficientSq m S c < (ConcentrationTorus.q S c)^2 :=
  MainTorus.strict_contractivity_of_progression_free S c hm hbox hk hnz
    (cutoff_of_le hk hkN hcut) hfree

/-- The actual concentration estimate with the global residual threshold
kappa N. In particular this stronger conclusion remains valid even if the
actual support contains only two terms. -/
theorem small_tail_global {d m N : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 0 < m) (hbox : Parseval.Bounded m S) (hk : 2 ≤ S.card) (hkN : S.card ≤ N)
    (hN : 3 ≤ N) (hE : Deletion.energy S c = 1)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (hDef : (ConcentrationTorus.q S c)^2 ≤ Real.rpow (N:ℝ) (1/(m:ℝ)))
    (a : Exponent d) (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖) :
    1 - ‖c a‖^2 < kappa N := by
  let δ : ℝ := (ConcentrationTorus.q S c)^2 - 1
  have hp := parseval_bound S c hbox
  rw [hE] at hp
  have hd0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hdsmall : δ < theta N := by
    have ht := degree_cutoff N m hN hm hcut
    dsimp [δ]
    linarith
  have hd1 : δ ≤ 1 := le_of_lt (hdsmall.trans (theta_lt_one N hN))
  have hc := concentration_torus S c δ hbox hk hE hd0 hd1
    (show (ConcentrationTorus.q S c)^2 - 1 ≤ δ from le_rfl) a hmax
  change 1 - ‖c a‖^2 ≤ C S.card * Real.rpow δ ((1/2:ℝ)^(S.card-2)) at hc
  have he : (1/2:ℝ)^(N-2) ≤ (1/2:ℝ)^(S.card-2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hkN 2)
  have heNN : 0 < (1/2:ℝ)^(N-2) := by positivity
  have hpow : Real.rpow δ ((1/2:ℝ)^(S.card-2)) ≤ Real.rpow δ ((1/2:ℝ)^(N-2)) :=
    Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 heNN.le he
  have hglobal : 1 - ‖c a‖^2 ≤ C N * Real.rpow δ ((1/2:ℝ)^(N-2)) :=
    hc.trans (mul_le_mul (C_mono hkN) hpow (Real.rpow_nonneg hd0 _)
      (C_pos N hN).le)
  exact Threshold.tail_below_threshold (C N) δ (theta N) ((1/2:ℝ)^(N-2))
    (1-‖c a‖^2) (kappa N) (C_pos N hN) hd0 hdsmall heNN hglobal
    (cutoff_identity N hN)

theorem coefficientSq_le_rpow_global {d m N : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (hm : 0 < m) (hkN : S.card ≤ N)
    (hE : Deletion.energy S c = 1) :
    coefficientSq m S c ≤ Real.rpow (N:ℝ) (1/(m:ℝ)) := by
  have hcast : (S.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast hkN
  exact (coefficientSq_unit_energy m hm S c hE).trans
    (Real.rpow_le_rpow (by positivity) hcast (by positivity))

/-- Theorem B(1) in normalized form, with the comparison factor and the
degree cutoff both depending on the prescribed bound N, not the actual
support cardinality. -/
theorem comparable_normalized_global {d m N : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hk : 2 ≤ S.card) (hkN : S.card ≤ N) (hN : 3 ≤ N)
    (hE : Deletion.energy S c = 1)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (a b : Exponent d) (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a)
    (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖)
    (hcomp : ‖c a‖ ≤ Comparable.K N * ‖c b‖) :
    coefficientSq m S c ≤ (ConcentrationTorus.q S c)^2 := by
  by_contra! hbad
  have hm0 : 0 < m := by omega
  have hDef := hbad.le.trans (coefficientSq_le_rpow_global S c hm0 hkN hE)
  have htail := small_tail_global S c hm0 hbox hk hkN hN hE hcut hDef a hmax
  have hEm : MainReduction.energy S c = 1 := hE
  have hsplit := MainReduction.energy_split S c ha
  rw [hEm] at hsplit
  have hbsq := MainReduction.coefficient_sq_le_tail S c hb hne
  have hbMass : ‖c b‖^2 ≤ 1-‖c a‖^2 := by linarith
  have ht : 1-‖c a‖^2 < 1/((Comparable.K N)^2+1) := by
    rw [Comparable.K_sq]
    exact htail
  have hsep := Threshold.coefficient_separation ‖c a‖ ‖c b‖ (1-‖c a‖^2)
    (Comparable.K N) (norm_nonneg _) (norm_nonneg _) (Comparable.K_nonneg _)
    (by ring) hbMass ht
  exact (not_lt_of_ge hcomp) hsep

/-- Theorem B(1) for arbitrary nonzero coefficients and prescribed bound N. -/
theorem comparable_global {d m N : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S) (hk : 2 ≤ S.card) (hkN : S.card ≤ N)
    (hN : 3 ≤ N) (hE : 0 < Deletion.energy S c)
    (hcut : Int.ceil (Real.log (N:ℝ) / Real.log (1+theta N)) + 1 ≤ (m:ℤ))
    (a b : Exponent d) (ha : a ∈ S) (hb : b ∈ S) (hne : b ≠ a)
    (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖)
    (hcomp : ‖c a‖ ≤ Comparable.K N * ‖c b‖) :
    coefficientSq m S c ≤ (ConcentrationTorus.q S c)^2 := by
  by_contra! hbad
  have hm0 : 0 < m := by omega
  let f := normalized S c
  have hfMax : ∀ j ∈ S, ‖f j‖ ≤ ‖f a‖ := by
    intro j hj
    change ‖normalizationScalar S c * c j‖ ≤ ‖normalizationScalar S c * c a‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax j hj) (norm_nonneg _)
  have hfComp : ‖f a‖ ≤ Comparable.K N * ‖f b‖ := by
    change ‖normalizationScalar S c * c a‖ ≤ Comparable.K N * ‖normalizationScalar S c * c b‖
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖normalizationScalar S c‖ * (Comparable.K N * ‖c b‖) :=
        mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)
      _ = _ := mul_left_comm _ _ _
  have hbad' : (ConcentrationTorus.q S f)^2 < coefficientSq m S f :=
    (normalized_violation_iff m hm0 S c TorusNorm.torusChi TorusNorm.torusChi_unit hE).2 hbad
  exact (not_lt_of_ge (comparable_normalized_global S f hm hbox hk hkN hN
    (normalized_energy S c hE) hcut a b ha hb hne hfMax hfComp)) hbad'

end BHProgressions.ThresholdMonotone
#print axioms BHProgressions.ThresholdMonotone.C_mono
#print axioms BHProgressions.ThresholdMonotone.kappa_anti
#print axioms BHProgressions.ThresholdMonotone.ratio_anti
#print axioms BHProgressions.ThresholdMonotone.theta_anti
#print axioms BHProgressions.ThresholdMonotone.cutoff_mono
#print axioms BHProgressions.ThresholdMonotone.cutoff_of_le
#print axioms BHProgressions.ThresholdMonotone.rigidity_global
#print axioms BHProgressions.ThresholdMonotone.strict_contractivity_global
#print axioms BHProgressions.ThresholdMonotone.small_tail_global
#print axioms BHProgressions.ThresholdMonotone.coefficientSq_le_rpow_global
#print axioms BHProgressions.ThresholdMonotone.comparable_normalized_global
#print axioms BHProgressions.ThresholdMonotone.comparable_global
