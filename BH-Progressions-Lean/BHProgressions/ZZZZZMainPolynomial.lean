import BHProgressions.ZZZZPolynomialTransfer
import BHProgressions.ZZZSmallSupport
import BHProgressions.ZZZThresholdMonotone
import BHProgressions.ZZZZCutoffDegree
import BHProgressions.WitnessAssembly
open scoped BigOperators
namespace BHProgressions.MainPolynomial
open PolynomialTransfer PolynomialBridge
variable {d : ℕ}
noncomputable def cutoff (N : ℕ) : ℤ :=
  Int.ceil (Real.log (N:ℝ) / Real.log (1+DegreeTail.theta N)) + 1

theorem polydisc_le_l1 (P : Poly d) :
    polydiscSup P ≤ ∑ a ∈ P.support, ‖P.coeff a‖ := by
  unfold polydiscSup
  let z : Polydisc (Fin d) := ⟨fun _ => 0, by simp⟩
  apply csSup_le (show (Set.range fun z : Polydisc (Fin d) =>
      ‖evalOnPolydisc P z‖).Nonempty from ⟨_, z, rfl⟩)
  rintro _ ⟨w, rfl⟩
  exact eval_polydisc_le_l1 P w

theorem support_l1 (P : Poly d) :
    (∑ ν ∈ support P, ‖coeff P ν‖) = ∑ a ∈ P.support, ‖P.coeff a‖ := by
  unfold support
  rw [Finset.sum_map]
  simp only [coeff_embedding]

theorem polydisc_eq_torus_of_small_support (P : Poly d)
    (hsmall : P.support.card ≤ 1) :
    polydiscSup P = ConcentrationTorus.q (support P) (coeff P) := by
  have hsmall' : (support P).card ≤ 1 := by rwa [support_card]
  have hl1 : ∑ ν ∈ support P, ‖coeff P ν‖ =
      ConcentrationTorus.q (support P) (coeff P) := by
    rcases Nat.eq_zero_or_pos (support P).card with hzero | hpos
    · have hS := Finset.card_eq_zero.mp hzero
      rw [hS, Finset.sum_empty]
      apply le_antisymm
      · exact TorusNorm.supNorm_nonneg ∅ (coeff P) TorusNorm.torusChi TorusNorm.torusChi_unit
      · simpa [ConcentrationTorus.q] using
          TorusNorm.supNorm_le_l1 (∅ : Finset (IntExp d)) (coeff P)
            TorusNorm.torusChi TorusNorm.torusChi_unit
    · obtain ⟨ν, hν⟩ := Finset.card_eq_one.mp (show (support P).card = 1 by omega)
      rw [hν, Finset.sum_singleton, SmallSupport.singleton_supNorm]
  apply le_antisymm
  · rw [← hl1, support_l1]
    exact polydisc_le_l1 P
  · exact torus_le_polydisc P

theorem equality_small_support (P : Poly d) (m : ℕ) (hm : 0 < m)
    (hsmall : P.support.card ≤ 1) :
    coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 := by
  rw [← coefficientSq_eq P m hm, polydisc_eq_torus_of_small_support P hsmall]
  have hsmall' : (support P).card ≤ 1 := by rwa [support_card]
  rcases Nat.eq_zero_or_pos (support P).card with hzero | hpos
  · rw [Finset.card_eq_zero.mp hzero]
    exact SmallSupport.empty_eq (coeff P) hm
  · exact SmallSupport.card_one_eq (support P) (coeff P) (by omega) hm

theorem rigidity_global (P : Poly d) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m)
    (hk : 2 ≤ P.support.card) (hkN : P.support.card ≤ N)
    (hcut : cutoff N ≤ (m:ℤ))
    (hComp : (polydiscSup P)^2 ≤ coefficientNormSq P (Witness.bhExponent m)) :
    ∃ a ∈ P.support, NativeCenter P a ∧
      ∀ j ∈ P.support, j ≠ a → ‖P.coeff j‖ < ‖P.coeff a‖ := by
  have hm0 : 0 < m := by omega
  have hComp' : (ConcentrationTorus.q (support P) (coeff P))^2 ≤
      CoefficientNorm.coefficientSq m (support P) (coeff P) := by
    rw [coefficientSq_eq P m hm0]
    exact (torus_sq_le_polydisc P).trans hComp
  have h3 : 3 ≤ P.support.card := by
    by_contra! hn
    have h2 : (support P).card = 2 := by rw [support_card]; omega
    exact (not_lt_of_ge hComp') (SmallSupport.card_two_strict
      (support P) (coeff P) h2 (support_coeff_ne_zero P) (by omega))
  have hc := ThresholdMonotone.cutoff_of_le h3 hkN hcut
  exact rigidity_polynomial P m hm hP h3 hc hComp

theorem strict_global (P : Poly d) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m)
    (hk : 2 ≤ P.support.card) (hkN : P.support.card ≤ N)
    (hcut : cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ P.support, ¬ NativeCenter P a) :
    coefficientNormSq P (Witness.bhExponent m) < (polydiscSup P)^2 := by
  by_contra! hc
  obtain ⟨a, ha, hcentre, _⟩ := rigidity_global P m N hm hP hk hkN hcut hc
  exact hfree a ha hcentre

theorem contractivity_iff_small (P : Poly d) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m)
    (hkN : P.support.card ≤ N) (hcut : cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ P.support, ¬ NativeCenter P a) :
    coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2 ∧
      (coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 ↔
        P.support.card ≤ 1) := by
  by_cases hsmall : P.support.card ≤ 1
  · have he := equality_small_support P m (by omega) hsmall
    exact ⟨he.le, fun _ => hsmall, fun _ => he⟩
  · have hs := strict_global P m N hm hP (by omega) hkN hcut hfree
    exact ⟨hs.le, fun h => False.elim ((ne_of_lt hs) h),
      fun h => False.elim (hsmall h)⟩

theorem contractivity_on_prescribed_support (P : Poly d) (T : Finset (NatExp d)) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m) (hsub : P.support ⊆ T)
    (hTN : T.card ≤ N) (hcut : cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ T, ∀ u ∈ T, ∀ v ∈ T, v ≠ a →
      ¬ (∀ i, u i + v i = a i + a i)) :
    coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2 ∧
      (coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 ↔
        P.support.card ≤ 1) := by
  apply contractivity_iff_small P m N hm hP ((Finset.card_le_card hsub).trans hTN) hcut
  intro a ha hcentre
  obtain ⟨u, hu, v, hv, hne, hmid⟩ := hcentre
  exact hfree a (hsub ha) u (hsub hu) v (hsub hv) hne hmid

/-- Theorem B(1) on a homogeneous polynomial with bounded support. -/
theorem comparable_polynomial (P : Poly d) (m N : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m) (hkN : P.support.card ≤ N)
    (hN : 3 ≤ N) (hcut : cutoff N ≤ (m:ℤ))
    (a b : NatExp d) (ha : a ∈ P.support) (hb : b ∈ P.support) (hne : b ≠ a)
    (hmax : ∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖)
    (hcomp : ‖P.coeff a‖ ≤ Comparable.K N * ‖P.coeff b‖) :
    coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2 := by
  let α := expEmbedding d a
  let β := expEmbedding d b
  have hα : α ∈ support P := Finset.mem_map.mpr ⟨a, ha, rfl⟩
  have hβ : β ∈ support P := Finset.mem_map.mpr ⟨b, hb, rfl⟩
  have hneq : β ≠ α := fun h => hne ((expEmbedding d).injective h)
  have hk : 2 ≤ (support P).card := Finset.one_lt_card.mpr ⟨α, hα, β, hβ, Ne.symm hneq⟩
  have hkN' : (support P).card ≤ N := by rwa [support_card]
  have hE := CoefficientNorm.energy_pos_of_nonzero (support P) (coeff P)
    ⟨α, hα, support_coeff_ne_zero P α hα⟩
  have hmax' : ∀ j ∈ support P, ‖coeff P j‖ ≤ ‖coeff P α‖ := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
    simpa only [α, coeff_embedding] using hmax x hx
  have hcomp' : ‖coeff P α‖ ≤ Comparable.K N * ‖coeff P β‖ := by
    simpa only [α, β, coeff_embedding] using hcomp
  rw [← coefficientSq_eq P m (by omega)]
  exact (ThresholdMonotone.comparable_global (support P) (coeff P) hm (homogeneous_bounded P hP)
    hk hkN' hN hE hcut α β hα hβ hneq hmax' hcomp').trans (torus_sq_le_polydisc P)

/-- No lower-degree assumption beyond the prescribed cutoff. -/
theorem contractivity_prescribed (P : Poly d) (T : Finset (NatExp d)) (m N : ℕ)
    (hP : P.IsHomogeneous m) (hsub : P.support ⊆ T)
    (hTN : T.card ≤ N) (hN : 3 ≤ N) (hcut : cutoff N ≤ (m:ℤ))
    (hfree : ∀ a ∈ T, ∀ u ∈ T, ∀ v ∈ T, v ≠ a →
      ¬ (∀ i, u i + v i = a i + a i)) :
    coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2 ∧
      (coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 ↔
        P.support.card ≤ 1) :=
  contractivity_on_prescribed_support P T m N (CutoffDegree.three_le_degree hN hcut)
    hP hsub hTN hcut hfree

/-- A progression in a prescribed homogeneous support obstructs the
constant-one inequality, with an actual polynomial on those monomials. -/
theorem obstruction_on_prescribed_support
    (T : Finset (NatExp d)) (a c b : NatExp d) (m : ℕ)
    (hm : 0 < m) (haT : a ∈ T) (hcT : c ∈ T) (hbT : b ∈ T)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : Poly d, P.IsHomogeneous m ∧ P.support ⊆ T ∧
      (polydiscSup P)^2 < coefficientNormSq P (Witness.bhExponent m) := by
  obtain ⟨P, hHom, hSupport, hGreatest, hCoeff⟩ :=
    WitnessAssembly.progression_polynomial_obstruction a c b m hm hmid hbc ha hc hb
  refine ⟨P, hHom, ?_, ?_⟩
  · rw [hSupport]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact haT
    · exact hcT
    · exact hbT
  · let M : ℝ := 1+4*Witness.epsilon m^2
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hsup : polydiscSup P ≤ Real.sqrt M := by
      unfold polydiscSup
      let z : Polydisc (Fin d) := ⟨fun _ => 0, by simp⟩
      apply csSup_le (show (Set.range fun z : Polydisc (Fin d) =>
        ‖evalOnPolydisc P z‖).Nonempty from ⟨_, z, rfl⟩)
      rintro _ ⟨w, rfl⟩
      have h := hGreatest.2 (show Complex.normSq (evalOnPolydisc P w) ∈
        Set.range (fun z : Polydisc (Fin d) => Complex.normSq (evalOnPolydisc P z)) from ⟨w, rfl⟩)
      rw [Complex.normSq_eq_norm_sq] at h
      change ‖evalOnPolydisc P w‖ ^ 2 ≤ M at h
      have hs := Real.sq_sqrt hM
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn)
        (show 0 < ‖evalOnPolydisc P w‖ + Real.sqrt M by
          linarith [Real.sqrt_nonneg M])
      nlinarith
    have h0 : 0 ≤ polydiscSup P :=
      (TorusNorm.supNorm_nonneg (support P) (coeff P) TorusNorm.torusChi
        TorusNorm.torusChi_unit).trans (torus_le_polydisc P)
    have hp := mul_nonneg (sub_nonneg.mpr hsup)
      (add_nonneg h0 (Real.sqrt_nonneg M))
    have hs : (polydiscSup P)^2 ≤ M := by
      nlinarith [Real.sq_sqrt hM]
    exact hs.trans_lt hCoeff

end BHProgressions.MainPolynomial
#print axioms BHProgressions.MainPolynomial.polydisc_le_l1
#print axioms BHProgressions.MainPolynomial.support_l1
#print axioms BHProgressions.MainPolynomial.polydisc_eq_torus_of_small_support
#print axioms BHProgressions.MainPolynomial.equality_small_support
#print axioms BHProgressions.MainPolynomial.rigidity_global
#print axioms BHProgressions.MainPolynomial.strict_global
#print axioms BHProgressions.MainPolynomial.contractivity_iff_small
#print axioms BHProgressions.MainPolynomial.contractivity_on_prescribed_support
#print axioms BHProgressions.MainPolynomial.comparable_polynomial

#print axioms BHProgressions.MainPolynomial.contractivity_prescribed
#print axioms BHProgressions.MainPolynomial.obstruction_on_prescribed_support
