import BHProgressions.Polynomial
import BHProgressions.PolydiscBound
import BHProgressions.ZZZMainTorus
open scoped BigOperators
namespace BHProgressions.PolynomialTransfer
open PolynomialBridge
variable {d : ℕ}
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev NatExp (d : ℕ) := Fin d →₀ ℕ
abbrev IntExp (d : ℕ) := Fin d → ℤ

noncomputable def expEmbedding (d : ℕ) : NatExp d ↪ IntExp d where
  toFun := intExponent
  inj' := by
    intro a b h
    ext i
    have hi := congrFun h i
    change (a i : ℤ) = (b i : ℤ) at hi
    exact_mod_cast hi

noncomputable def naturalExponent (v : IntExp d) : NatExp d :=
  Finsupp.equivFunOnFinite.symm (fun i => (v i).toNat)

theorem naturalExponent_embedding (a : NatExp d) :
    naturalExponent (expEmbedding d a) = a := by
  ext i
  change ((a i : ℤ).toNat) = a i
  simp

noncomputable def support (P : Poly d) : Finset (IntExp d) :=
  P.support.map (expEmbedding d)

noncomputable def coeff (P : Poly d) (ν : IntExp d) : ℂ :=
  P.coeff (naturalExponent ν)

theorem coeff_embedding (P : Poly d) (a : NatExp d) :
    coeff P (expEmbedding d a) = P.coeff a := by
  simp only [coeff, naturalExponent_embedding]

theorem support_card (P : Poly d) : (support P).card = P.support.card := by
  simp [support]

theorem support_coeff_ne_zero (P : Poly d) (ν : IntExp d) (hν : ν ∈ support P) :
    coeff P ν ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hν
  rw [coeff_embedding]
  exact MvPolynomial.mem_support_iff.mp ha

theorem homogeneous_bounded (P : Poly d) {m : ℕ} (hP : P.IsHomogeneous m) :
    Parseval.Bounded m (support P) := by
  intro ν hν i
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hν
  have hdeg : a.degree = m := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp ha) (hP.coeff_eq_zero hne)
  have hi : a i ≤ m := by
    rw [← hdeg, degree_eq_sum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  change 0 ≤ (a i : ℤ) ∧ (a i : ℤ) ≤ (m : ℤ)
  exact ⟨by positivity, by exact_mod_cast hi⟩

theorem evaluate_eq (P : Poly d) (z : Fin d → Circle) :
    TorusNorm.evaluate (support P) (coeff P) TorusNorm.torusChi z =
      MvPolynomial.eval (fun i => (z i : ℂ)) P := by
  rw [MvPolynomial.eval_eq']
  unfold TorusNorm.evaluate support
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_embedding]
  congr 1
  change (torusChar (intExponent a) z : ℂ) = ∏ i, (z i : ℂ)^a i
  rw [torusChar_nat]
  exact Finsupp.prod_fintype a _ (fun _ => pow_zero _)

theorem bhExponent_eq (m : ℕ) :
    CoefficientNorm.q m = Witness.bhExponent m := by
  unfold CoefficientNorm.q CoefficientNorm.s Witness.bhExponent
  ring

theorem coefficientSq_eq (P : Poly d) (m : ℕ) (hm : 0 < m) :
    CoefficientNorm.coefficientSq m (support P) (coeff P) =
      coefficientNormSq P (Witness.bhExponent m) := by
  rw [CoefficientNorm.coefficientSq_eq_q m hm, bhExponent_eq]
  unfold coefficientNormSq coefficientQSum support
  rw [Finset.sum_map]
  simp only [coeff_embedding]
  rfl

noncomputable def polydiscSup (P : Poly d) : ℝ :=
  sSup (Set.range fun z : Polydisc (Fin d) => ‖evalOnPolydisc P z‖)

theorem eval_polydisc_le_l1 (P : Poly d) (z : Polydisc (Fin d)) :
    ‖evalOnPolydisc P z‖ ≤ ∑ a ∈ P.support, ‖P.coeff a‖ := by
  unfold evalOnPolydisc
  rw [MvPolynomial.eval_eq']
  calc
    _ ≤ ∑ a ∈ P.support, ‖P.coeff a * ∏ i, z.val i ^ a i‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (PolydiscBound.monomial_norm_le_one a z.val z.property)

theorem polydiscRange_bdd (P : Poly d) :
    BddAbove (Set.range fun z : Polydisc (Fin d) => ‖evalOnPolydisc P z‖) := by
  refine ⟨∑ a ∈ P.support, ‖P.coeff a‖, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact eval_polydisc_le_l1 P z

theorem polydisc_eval_le_sup (P : Poly d) (z : Polydisc (Fin d)) :
    ‖evalOnPolydisc P z‖ ≤ polydiscSup P :=
  le_csSup (polydiscRange_bdd P) ⟨z, rfl⟩

theorem torus_le_polydisc (P : Poly d) :
    ConcentrationTorus.q (support P) (coeff P) ≤ polydiscSup P := by
  unfold ConcentrationTorus.q TorusNorm.supNorm
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  change ‖TorusNorm.evaluate (support P) (coeff P) TorusNorm.torusChi z‖ ≤ polydiscSup P
  rw [evaluate_eq]
  exact polydisc_eval_le_sup P (torusToPolydisc z)

theorem torus_sq_le_polydisc (P : Poly d) :
    (ConcentrationTorus.q (support P) (coeff P))^2 ≤ (polydiscSup P)^2 := by
  have h := torus_le_polydisc P
  have h0 : 0 ≤ ConcentrationTorus.q (support P) (coeff P) :=
    TorusNorm.supNorm_nonneg _ _ TorusNorm.torusChi TorusNorm.torusChi_unit
  have hprod := mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg h0 (h0.trans h))
  nlinarith

def NativeCenter (P : Poly d) (a : NatExp d) : Prop :=
  ∃ u ∈ P.support, ∃ v ∈ P.support, v ≠ a ∧
    ∀ i, u i + v i = a i + a i

theorem center_transport (P : Poly d) (a : NatExp d)
    (h : MainReduction.progressionCenter (support P) (expEmbedding d a)) :
    NativeCenter P a := by
  obtain ⟨δ, hd, hlo, hhi⟩ := h
  obtain ⟨u, hu, heqU⟩ := Finset.mem_map.mp hlo
  obtain ⟨v, hv, heqV⟩ := Finset.mem_map.mp hhi
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · intro hva
    apply hd
    subst v
    funext i
    have hi := congrFun heqV i
    change (a i : ℤ) = (a i : ℤ) + δ i at hi
    change δ i = 0
    omega
  · intro i
    have hiU := congrFun heqU i
    have hiV := congrFun heqV i
    change (u i : ℤ) = (a i : ℤ) - δ i at hiU
    change (v i : ℤ) = (a i : ℤ) + δ i at hiV
    omega

theorem rigidity_polynomial (P : Poly d) (m : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m)
    (hN : 3 ≤ P.support.card)
    (hcut : Int.ceil (Real.log (P.support.card:ℝ) /
      Real.log (1+DegreeTail.theta P.support.card)) + 1 ≤ (m:ℤ))
    (hComp : (polydiscSup P)^2 ≤ coefficientNormSq P (Witness.bhExponent m)) :
    ∃ a ∈ P.support, NativeCenter P a ∧
      ∀ j ∈ P.support, j ≠ a → ‖P.coeff j‖ < ‖P.coeff a‖ := by
  have hm0 : 0 < m := by omega
  have hN' : 3 ≤ (support P).card := by rwa [support_card]
  have hcut' : Int.ceil (Real.log ((support P).card:ℝ) /
      Real.log (1+DegreeTail.theta (support P).card)) + 1 ≤ (m:ℤ) := by
    rwa [support_card]
  have hComp' : (ConcentrationTorus.q (support P) (coeff P))^2 ≤
      CoefficientNorm.coefficientSq m (support P) (coeff P) := by
    rw [coefficientSq_eq P m hm0]
    exact (torus_sq_le_polydisc P).trans hComp
  obtain ⟨ν, hν, hcenter, hmax⟩ := MainTorus.rigidity (support P) (coeff P) hm
    (homogeneous_bounded P hP) hN' (support_coeff_ne_zero P) hcut' hComp'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hν
  refine ⟨a, ha, center_transport P a hcenter, ?_⟩
  intro j hj hjne
  have hmem : expEmbedding d j ∈ support P := Finset.mem_map.mpr ⟨j, hj, rfl⟩
  have hne : expEmbedding d j ≠ expEmbedding d a :=
    fun h => hjne ((expEmbedding d).injective h)
  simpa only [coeff_embedding] using hmax (expEmbedding d j) hmem hne

theorem strict_polynomial_free (P : Poly d) (m : ℕ)
    (hm : 3 ≤ m) (hP : P.IsHomogeneous m)
    (hN : 3 ≤ P.support.card)
    (hcut : Int.ceil (Real.log (P.support.card:ℝ) /
      Real.log (1+DegreeTail.theta P.support.card)) + 1 ≤ (m:ℤ))
    (hfree : ∀ a ∈ P.support, ¬ NativeCenter P a) :
    coefficientNormSq P (Witness.bhExponent m) < (polydiscSup P)^2 := by
  by_contra! hc
  obtain ⟨a, ha, hc', _⟩ := rigidity_polynomial P m hm hP hN hcut hc
  exact hfree a ha hc'

end BHProgressions.PolynomialTransfer
#print axioms BHProgressions.PolynomialTransfer.naturalExponent_embedding
#print axioms BHProgressions.PolynomialTransfer.coeff_embedding
#print axioms BHProgressions.PolynomialTransfer.support_card
#print axioms BHProgressions.PolynomialTransfer.support_coeff_ne_zero
#print axioms BHProgressions.PolynomialTransfer.homogeneous_bounded
#print axioms BHProgressions.PolynomialTransfer.evaluate_eq
#print axioms BHProgressions.PolynomialTransfer.bhExponent_eq
#print axioms BHProgressions.PolynomialTransfer.coefficientSq_eq
#print axioms BHProgressions.PolynomialTransfer.eval_polydisc_le_l1
#print axioms BHProgressions.PolynomialTransfer.polydiscRange_bdd
#print axioms BHProgressions.PolynomialTransfer.polydisc_eval_le_sup
#print axioms BHProgressions.PolynomialTransfer.torus_le_polydisc
#print axioms BHProgressions.PolynomialTransfer.torus_sq_le_polydisc
#print axioms BHProgressions.PolynomialTransfer.center_transport
#print axioms BHProgressions.PolynomialTransfer.rigidity_polynomial
#print axioms BHProgressions.PolynomialTransfer.strict_polynomial_free
