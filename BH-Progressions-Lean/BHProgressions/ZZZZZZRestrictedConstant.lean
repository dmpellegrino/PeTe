import BHProgressions.ZZZZZMainPolynomial

/-! The optimal restricted BH constant, expressed as the supremum
of the actual coefficient-norm to polydisc-norm ratio over nonzero
homogeneous polynomials supported inside a prescribed finite set.
This records the constant itself, rather than only squared inequalities. -/

open scoped BigOperators
namespace BHProgressions.RestrictedConstant
open PolynomialTransfer PolynomialBridge
variable {d : ℕ}

/-- The usual (unsquared) coefficient norm divided by the actual
supremum norm on the closed polydisc. -/
noncomputable def ratio (m : ℕ) (P : Poly d) : ℝ :=
  Real.sqrt (coefficientNormSq P (Witness.bhExponent m)) / polydiscSup P

/-- The square root of the squared coefficient expression is exactly
the usual ℓ_q coefficient norm. -/
theorem sqrt_coefficientNormSq (P : Poly d) (q : ℝ) (hq : 0 < q) :
    Real.sqrt (coefficientNormSq P q) = Real.rpow (coefficientQSum P q) (1/q) := by
  have hsum : 0 ≤ coefficientQSum P q := by
    unfold coefficientQSum
    exact Finset.sum_nonneg fun a ha => Real.rpow_nonneg (norm_nonneg _) _
  unfold coefficientNormSq
  rw [Real.sqrt_eq_rpow]
  change ((coefficientQSum P q)^(2/q))^(1/2:ℝ) = (coefficientQSum P q)^(1/q)
  rw [← Real.rpow_mul hsum]
  congr 1
  field_simp [ne_of_gt hq]; ring

theorem ratio_eq_qnorm (m : ℕ) (hm : 0 < m) (P : Poly d) :
    ratio m P =
      Real.rpow (coefficientQSum P (Witness.bhExponent m)) (1 / Witness.bhExponent m) /
        polydiscSup P := by
  have hq : 0 < Witness.bhExponent m := by
    rw [← bhExponent_eq]
    unfold CoefficientNorm.q
    exact mul_pos (by norm_num) (CoefficientNorm.s_pos m hm)
  unfold ratio
  rw [sqrt_coefficientNormSq P _ hq]

/-- Ratios defining the restricted constant, omitting the zero polynomial. -/
def ratios (m : ℕ) (T : Finset (NatExp d)) : Set ℝ :=
  {r | ∃ P : Poly d, P ≠ 0 ∧ P.IsHomogeneous m ∧
    P.support ⊆ T ∧ ratio m P = r}

/-- The optimal restricted Bohnenblust–Hille constant. -/
noncomputable def D (m : ℕ) (T : Finset (NatExp d)) : ℝ :=
  sSup (ratios m T)

theorem polydisc_nonneg (P : Poly d) : 0 ≤ polydiscSup P :=
  (TorusNorm.supNorm_nonneg (support P) (coeff P) TorusNorm.torusChi
    TorusNorm.torusChi_unit).trans (torus_le_polydisc P)

/-- A nonzero homogeneous polynomial has strictly positive supremum norm:
Parseval gives a positive coefficient energy bounded by its squared norm. -/
theorem polydisc_pos (P : Poly d) (m : ℕ) (hP : P.IsHomogeneous m)
    (h0 : P ≠ 0) : 0 < polydiscSup P := by
  obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr h0
  have ha' : expEmbedding d a ∈ support P := Finset.mem_map.mpr ⟨a, ha, rfl⟩
  have hE := CoefficientNorm.energy_pos_of_nonzero (support P) (coeff P)
    ⟨expEmbedding d a, ha', support_coeff_ne_zero P _ ha'⟩
  have hsq := hE.trans_le ((ConcentrationTorus.parseval_bound (support P) (coeff P)
    (homogeneous_bounded P hP)).trans (torus_sq_le_polydisc P))
  by_contra! hn
  have heq : polydiscSup P = 0 := le_antisymm hn (polydisc_nonneg P)
  rw [heq] at hsq
  norm_num at hsq

/-- A squared comparison gives exactly the usual norm-ratio comparison. -/
theorem ratio_le_one (P : Poly d) (m : ℕ) (hP : P.IsHomogeneous m) (h0 : P ≠ 0)
    (hcmp : coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2) :
    ratio m P ≤ 1 := by
  have hp := polydisc_pos P m hP h0
  have hs := Real.sqrt_le_sqrt hcmp
  rw [Real.sqrt_sq hp.le] at hs
  unfold ratio
  exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hs)

theorem one_lt_ratio (P : Poly d) (m : ℕ) (hP : P.IsHomogeneous m) (h0 : P ≠ 0)
    (hcmp : (polydiscSup P)^2 < coefficientNormSq P (Witness.bhExponent m)) :
    1 < ratio m P := by
  have hp := polydisc_pos P m hP h0
  have hs := Real.sqrt_lt_sqrt (sq_nonneg (polydiscSup P)) hcmp
  rw [Real.sqrt_sq hp.le] at hs
  unfold ratio
  exact (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hs)

/-- Equality of the norm ratio and equality of the squared norms are
equivalent for every nonzero homogeneous polynomial. -/
theorem ratio_eq_one_iff_squared (P : Poly d) (m : ℕ) (hP : P.IsHomogeneous m)
    (h0 : P ≠ 0) :
    ratio m P = 1 ↔ coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 := by
  have hp := polydisc_pos P m hP h0
  have hc : 0 ≤ coefficientNormSq P (Witness.bhExponent m) := by
    unfold coefficientNormSq coefficientQSum
    exact Real.rpow_nonneg (Finset.sum_nonneg fun a ha => Real.rpow_nonneg (norm_nonneg _) _) _
  unfold ratio
  constructor
  · intro he
    have hr := (div_eq_iff hp.ne').mp he
    rw [one_mul] at hr
    calc
      coefficientNormSq P (Witness.bhExponent m) =
        (Real.sqrt (coefficientNormSq P (Witness.bhExponent m)))^2 := (Real.sq_sqrt hc).symm
      _ = _ := by rw [hr]
  · intro he
    rw [he, Real.sqrt_sq hp.le, div_self hp.ne']

/-- Unsquared B(1), including the monomial case where no second
nonzero coefficient exists. -/
theorem ratio_comparable_or_monomial (P : Poly d) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m) (h0 : P ≠ 0)
    (hkN : P.support.card ≤ N) (hN : 3 ≤ N)
    (hcut : MainPolynomial.cutoff N ≤ (m:ℤ))
    (hcase : P.support.card ≤ 1 ∨
      ∃ a ∈ P.support, ∃ b ∈ P.support, b ≠ a ∧
        (∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖) ∧
        ‖P.coeff a‖ ≤ Comparable.K N * ‖P.coeff b‖) :
    ratio m P ≤ 1 := by
  apply ratio_le_one P m hP h0
  rcases hcase with hsmall | ⟨a, ha, b, hb, hne, hmax, hcmp⟩
  · exact (MainPolynomial.equality_small_support P m (by omega) hsmall).le
  · exact MainPolynomial.comparable_polynomial P m N hm hP hkN hN hcut
      a b ha hb hne hmax hcmp

/-- Equality in the unsquared progression-free inequality for a
nonzero polynomial is precisely the monomial case. -/
theorem ratio_eq_one_iff_monomial (P : Poly d) (m N : ℕ) (T : Finset (NatExp d))
    (hP : P.IsHomogeneous m) (h0 : P ≠ 0) (hsub : P.support ⊆ T)
    (hTN : T.card ≤ N) (hN : 3 ≤ N)
    (hcut : MainPolynomial.cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ T, ∀ u ∈ T, ∀ v ∈ T, v ≠ a →
      ¬ (∀ i, u i + v i = a i + a i)) :
    ratio m P = 1 ↔ P.support.card = 1 := by
  have hcard : 0 < P.support.card := Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr h0)
  rw [ratio_eq_one_iff_squared P m hP h0,
    (MainPolynomial.contractivity_prescribed P T m N hP hsub hTN hN hcut hfree).2]
  omega

/-- Even unrestricted supports of bounded cardinality give a finite
ratio bound; this justifies comparisons with the restricted supremum. -/
theorem ratio_bound (m : ℕ) (hm : 0 < m) (T : Finset (NatExp d))
    (P : Poly d) (hP : P.IsHomogeneous m) (h0 : P ≠ 0) (hsub : P.support ⊆ T) :
    ratio m P ≤ Real.sqrt ((T.card:ℝ)^(1/(m:ℝ))) := by
  let K : ℝ := (T.card:ℝ)^(1/(m:ℝ))
  let J : ℝ := ((support P).card:ℝ)^(1/(m:ℝ))
  have hp := polydisc_pos P m hP h0
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hJK : J ≤ K := by
    dsimp [J, K]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [support_card]
    exact_mod_cast Finset.card_le_card hsub
  have hE := ConcentrationTorus.parseval_bound (support P) (coeff P)
    (homogeneous_bounded P hP)
  have hc := CoefficientNorm.coefficientSq_le_card_energy m hm (support P) (coeff P)
  rw [coefficientSq_eq P m hm] at hc
  have hs : coefficientNormSq P (Witness.bhExponent m) ≤ K * (polydiscSup P)^2 := by
    calc
      _ ≤ J * Deletion.energy (support P) (coeff P) := hc
      _ ≤ J * (ConcentrationTorus.q (support P) (coeff P))^2 :=
        mul_le_mul_of_nonneg_left hE hJ0
      _ ≤ J * (polydiscSup P)^2 := mul_le_mul_of_nonneg_left (torus_sq_le_polydisc P) hJ0
      _ ≤ K * (polydiscSup P)^2 := mul_le_mul_of_nonneg_right hJK (sq_nonneg _)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hroot := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul hK0, Real.sqrt_sq hp.le] at hroot
  unfold ratio
  exact (div_le_iff₀ hp).mpr hroot

theorem ratios_bddAbove (m : ℕ) (hm : 0 < m) (T : Finset (NatExp d)) :
    BddAbove (ratios m T) := by
  refine ⟨Real.sqrt ((T.card:ℝ)^(1/(m:ℝ))), ?_⟩
  rintro r ⟨P, h0, hP, hsub, rfl⟩
  exact ratio_bound m hm T P hP h0 hsub

/-- A monomial from the prescribed homogeneous set realizes ratio one. -/
theorem monomial_ratio (m : ℕ) (hm : 0 < m) (T : Finset (NatExp d))
    (a : NatExp d) (ha : a ∈ T) (hdeg : a.degree = m) :
    1 ∈ ratios m T := by
  classical
  let P : Poly d := MvPolynomial.monomial a (1:ℂ)
  have hs : P.support = {a} := by
    simp [P, MvPolynomial.support_monomial]
  have hP : P.IsHomogeneous m := MvPolynomial.isHomogeneous_monomial _ hdeg
  have h0 : P ≠ 0 := MvPolynomial.support_nonempty.mp (by rw [hs]; simp)
  have hsub : P.support ⊆ T := by rwa [hs, Finset.singleton_subset_iff]
  have hsmall : P.support.card ≤ 1 := by rw [hs]; simp
  have he := MainPolynomial.equality_small_support P m hm hsmall
  have hp := polydisc_pos P m hP h0
  refine ⟨P, h0, hP, hsub, ?_⟩
  unfold ratio
  rw [he, Real.sqrt_sq hp.le, div_self hp.ne']

theorem D_ge_one (m : ℕ) (hm : 0 < m) (T : Finset (NatExp d))
    (a : NatExp d) (ha : a ∈ T) (hdeg : a.degree = m) :
    1 ≤ D m T :=
  le_csSup (ratios_bddAbove m hm T) (monomial_ratio m hm T a ha hdeg)

/-- Theorem A(1): the actual optimal restricted constant equals one,
under the manuscript cutoff and the progression-free hypothesis. -/
theorem D_eq_one (m N : ℕ) (T : Finset (NatExp d))
    (hT : T.Nonempty) (hdeg : ∀ a ∈ T, a.degree = m)
    (hTN : T.card ≤ N) (hN : 3 ≤ N)
    (hcut : MainPolynomial.cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ T, ∀ u ∈ T, ∀ v ∈ T, v ≠ a →
      ¬ (∀ i, u i + v i = a i + a i)) :
    D m T = 1 := by
  have hm3 := CutoffDegree.three_le_degree hN hcut
  have hm : 0 < m := by omega
  obtain ⟨a, ha⟩ := hT
  have hmem := monomial_ratio m hm T a ha (hdeg a ha)
  apply le_antisymm
  · unfold D
    apply csSup_le ⟨1, hmem⟩
    rintro r ⟨P, h0, hP, hsub, rfl⟩
    apply ratio_le_one P m hP h0
    exact (MainPolynomial.contractivity_prescribed P T m N hP hsub hTN hN hcut hfree).1
  · exact le_csSup (ratios_bddAbove m hm T) hmem

/-- A nontrivial progression yields a constant strictly greater than one. -/
theorem D_gt_one_of_progression (m : ℕ) (hm : 0 < m) (T : Finset (NatExp d))
    (a c b : NatExp d) (haT : a ∈ T) (hcT : c ∈ T) (hbT : b ∈ T)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    1 < D m T := by
  obtain ⟨P, hP, hsub, hstrict⟩ :=
    MainPolynomial.obstruction_on_prescribed_support T a c b m hm
      haT hcT hbT hmid hbc ha hc hb
  have h0 : P ≠ 0 := by
    intro he
    subst P
    have hq : 0 < Witness.bhExponent m := by
      rw [← bhExponent_eq]
      unfold CoefficientNorm.q
      exact mul_pos (by norm_num) (CoefficientNorm.s_pos m hm)
    have hz : coefficientNormSq (0 : Poly d) (Witness.bhExponent m) = 0 := by
      unfold coefficientNormSq coefficientQSum
      rw [MvPolynomial.support_zero, Finset.sum_empty]
      change (0:ℝ)^(2 / Witness.bhExponent m) = 0
      exact Real.zero_rpow (ne_of_gt (div_pos (by norm_num) hq))
    rw [hz] at hstrict
    exact (not_lt_of_ge (sq_nonneg _)) hstrict
  have hmem : ratio m P ∈ ratios m T := ⟨P, h0, hP, hsub, rfl⟩
  exact (one_lt_ratio P m hP h0 hstrict).trans_le (le_csSup (ratios_bddAbove m hm T) hmem)

end BHProgressions.RestrictedConstant

#print axioms BHProgressions.RestrictedConstant.sqrt_coefficientNormSq
#print axioms BHProgressions.RestrictedConstant.ratio_eq_qnorm
#print axioms BHProgressions.RestrictedConstant.ratio_eq_one_iff_squared
#print axioms BHProgressions.RestrictedConstant.ratio_comparable_or_monomial
#print axioms BHProgressions.RestrictedConstant.ratio_eq_one_iff_monomial
#print axioms BHProgressions.RestrictedConstant.polydisc_nonneg
#print axioms BHProgressions.RestrictedConstant.polydisc_pos
#print axioms BHProgressions.RestrictedConstant.ratio_le_one
#print axioms BHProgressions.RestrictedConstant.one_lt_ratio
#print axioms BHProgressions.RestrictedConstant.ratio_bound
#print axioms BHProgressions.RestrictedConstant.ratios_bddAbove
#print axioms BHProgressions.RestrictedConstant.monomial_ratio
#print axioms BHProgressions.RestrictedConstant.D_ge_one
#print axioms BHProgressions.RestrictedConstant.D_eq_one
#print axioms BHProgressions.RestrictedConstant.D_gt_one_of_progression
