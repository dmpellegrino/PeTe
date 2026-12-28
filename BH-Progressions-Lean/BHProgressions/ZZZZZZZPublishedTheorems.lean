import BHProgressions.ZZZZZZRestrictedConstant

/-! Manuscript-level statements of Theorem A and Theorem B(1) with
the explicit threshold (3.2), the usual unpowered coefficient norm,
the actual polydisc supremum, and the optimal restricted constant. -/

open scoped BigOperators

namespace BHProgressions.PublishedTheorems
open PolynomialTransfer PolynomialBridge RestrictedConstant
variable {d : ℕ}

/-- Degree threshold (3.2). -/
noncomputable def M_N (N : ℕ) : ℤ :=
  max 3 (1 + Int.ceil (Real.log (N:ℝ) / Real.log (1+DegreeTail.theta N)))

theorem cutoff_iff (N m : ℕ) (hN : 3 ≤ N) :
    M_N N ≤ (m:ℤ) ↔ MainPolynomial.cutoff N ≤ (m:ℤ) := by
  unfold M_N MainPolynomial.cutoff
  rw [add_comm 1, max_le_iff]
  constructor
  · exact And.right
  · intro h
    have h3 : 3 ≤ m := CutoffDegree.three_le_degree hN h
    exact ⟨by exact_mod_cast h3, h⟩

/-- A nontrivial three-term arithmetic progression in a prescribed support. -/
def Progression (T : Finset (NatExp d)) : Prop :=
  ∃ a ∈ T, ∃ u ∈ T, ∃ v ∈ T, v ≠ a ∧ ∀ i, u i + v i = a i + a i

def ProgressionFree (T : Finset (NatExp d)) : Prop := ¬ Progression T

theorem progressionFree_iff (T : Finset (NatExp d)) :
    ProgressionFree T ↔
      ∀ a ∈ T, ∀ u ∈ T, ∀ v ∈ T, v ≠ a → ¬ (∀ i, u i + v i = a i + a i) := by
  constructor
  · intro h a ha u hu v hv hn hm
    exact h ⟨a, ha, u, hu, v, hv, hn, hm⟩
  · intro h hAP
    obtain ⟨a, ha, u, hu, v, hv, hn, hm⟩ := hAP
    exact h a ha u hu v hv hn hm

/-- Ordinary coefficient norm at the Bohnenblust–Hille exponent. -/
noncomputable def BHNorm {ι : Type*} (P : MvPolynomial ι ℂ) (m : ℕ) : ℝ :=
  Real.rpow (coefficientQSum P (2*(m:ℝ)/((m:ℝ)+1)))
    (1/(2*(m:ℝ)/((m:ℝ)+1)))

theorem bhNorm_eq_sqrt (P : Poly d) (m : ℕ) (hm : 0 < m) :
    BHNorm P m = Real.sqrt (coefficientNormSq P (Witness.bhExponent m)) := by
  unfold BHNorm
  change Real.rpow (coefficientQSum P (Witness.bhExponent m))
    (1/Witness.bhExponent m) = _
  symm
  apply sqrt_coefficientNormSq
  unfold Witness.bhExponent
  positivity

theorem bhNorm_le_iff (P : Poly d) (m : ℕ) (hm : 0 < m) :
    BHNorm P m ≤ polydiscSup P ↔
      coefficientNormSq P (Witness.bhExponent m) ≤ (polydiscSup P)^2 := by
  rw [bhNorm_eq_sqrt P m hm]
  have hc : 0 ≤ coefficientNormSq P (Witness.bhExponent m) := by
    unfold coefficientNormSq coefficientQSum
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  constructor
  · intro h
    rw [← Real.sq_sqrt hc]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  · intro h
    simpa only [Real.sqrt_sq (polydisc_nonneg P)] using Real.sqrt_le_sqrt h

theorem bhNorm_eq_iff (P : Poly d) (m : ℕ) (hm : 0 < m) :
    BHNorm P m = polydiscSup P ↔
      coefficientNormSq P (Witness.bhExponent m) = (polydiscSup P)^2 := by
  have hc : 0 ≤ coefficientNormSq P (Witness.bhExponent m) := by
    unfold coefficientNormSq coefficientQSum
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
  rw [bhNorm_eq_sqrt P m hm]
  constructor
  · intro h
    rw [← Real.sq_sqrt hc, h]
  · intro h
    rw [h, Real.sqrt_sq (polydisc_nonneg P)]

/-- Theorem A(1), with the actual optimal restricted constant and the
monomial-only equality statement (also valid for smaller nonempty T). -/
theorem theoremA_one (m N : ℕ) (T : Finset (NatExp d))
    (hN : 3 ≤ N) (hcut : M_N N ≤ (m:ℤ))
    (hT : T.Nonempty) (hTN : T.card ≤ N)
    (hdeg : ∀ a ∈ T, a.degree = m) (hfree : ProgressionFree T) :
    D m T = 1 ∧ ∀ P : Poly d, P.IsHomogeneous m → P ≠ 0 → P.support ⊆ T →
      BHNorm P m ≤ polydiscSup P ∧
      (BHNorm P m = polydiscSup P ↔ P.support.card = 1) := by
  have hc := (cutoff_iff N m hN).mp hcut
  have hm : 0 < m := by have := CutoffDegree.three_le_degree hN hc; omega
  have hf := (progressionFree_iff T).mp hfree
  refine ⟨D_eq_one m N T hT hdeg hTN hN hc hf, ?_⟩
  intro P hP h0 hsub
  have hs := MainPolynomial.contractivity_prescribed P T m N hP hsub hTN hN hc hf
  refine ⟨(bhNorm_le_iff P m hm).mpr hs.1, ?_⟩
  rw [bhNorm_eq_iff P m hm, hs.2]
  have hpos : 0 < P.support.card :=
    Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr h0)
  omega

/-- Theorem A(2): a progression forces both a specific violation and an
optimal restricted constant strictly larger than one. -/
theorem theoremA_two (m : ℕ) (T : Finset (NatExp d))
    (hm : 0 < m) (hdeg : ∀ a ∈ T, a.degree = m) (hAP : Progression T) :
    1 < D m T ∧ ∃ P : Poly d, P.IsHomogeneous m ∧ P.support ⊆ T ∧
      polydiscSup P < BHNorm P m := by
  obtain ⟨a, ha, u, hu, v, hv, hne, hmid⟩ := hAP
  refine ⟨D_gt_one_of_progression m hm T u a v hu ha hv hmid hne
    (hdeg u hu) (hdeg a ha) (hdeg v hv), ?_⟩
  obtain ⟨P, hP, hsub, hstrict⟩ :=
    MainPolynomial.obstruction_on_prescribed_support T u a v m hm hu ha hv
      hmid hne (hdeg u hu) (hdeg a ha) (hdeg v hv)
  exact ⟨P, hP, hsub, lt_of_not_ge fun h => (not_le_of_gt hstrict)
    ((bhNorm_le_iff P m hm).mp h)⟩

/-- Exact iff formulation combining the two clauses of Theorem A. -/
theorem D_eq_one_iff (m N : ℕ) (T : Finset (NatExp d))
    (hN : 3 ≤ N) (hcut : M_N N ≤ (m:ℤ)) (hT : T.Nonempty)
    (hTN : T.card ≤ N) (hdeg : ∀ a ∈ T, a.degree = m) :
    D m T = 1 ↔ ProgressionFree T := by
  constructor
  · intro h hAP
    have hm : 0 < m := by
      have := CutoffDegree.three_le_degree hN ((cutoff_iff N m hN).mp hcut)
      omega
    have hgt := (theoremA_two m T hm hdeg hAP).1
    linarith
  · exact fun h => (theoremA_one m N T hN hcut hT hTN hdeg h).1

/-- Theorem A(3): the sole coefficient attaining the maximum has an
exponent that is the center of a progression in the actual support. -/
theorem theoremA_three (P : Poly d) (m N : ℕ)
    (hN : 3 ≤ N) (hcut : M_N N ≤ (m:ℤ))
    (hP : P.IsHomogeneous m) (hPN : P.support.card ≤ N)
    (hbad : polydiscSup P < BHNorm P m) :
    ∃ a ∈ P.support, NativeCenter P a ∧
      ∀ j ∈ P.support, j ≠ a → ‖P.coeff j‖ < ‖P.coeff a‖ := by
  have hc := (cutoff_iff N m hN).mp hcut
  have hm3 := CutoffDegree.three_le_degree hN hc
  have hm : 0 < m := by omega
  have hbad' : (polydiscSup P)^2 < coefficientNormSq P (Witness.bhExponent m) :=
    lt_of_not_ge fun h => (not_le_of_gt hbad) ((bhNorm_le_iff P m hm).mpr h)
  have hk : 2 ≤ P.support.card := by
    by_contra! hk
    have he := MainPolynomial.equality_small_support P m hm (by omega)
    linarith
  exact MainPolynomial.rigidity_global P m N hm3 hP hk hPN hc hbad'.le

/-- Explicit two-largest-moduli condition in Theorem B(1). -/
def ComparableOrMonomial (P : Poly d) (N : ℕ) : Prop :=
  P.support.card ≤ 1 ∨
    ∃ a ∈ P.support, ∃ b ∈ P.support, b ≠ a ∧
      (∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖) ∧
      (∀ j ∈ P.support, j ≠ a → ‖P.coeff j‖ ≤ ‖P.coeff b‖) ∧
      ‖P.coeff a‖ ≤ 4 * Real.rpow ((N-1:ℕ):ℝ) (3/2) * ‖P.coeff b‖

/-- Theorem B(1), in the ordinary coefficient norm. -/
theorem theoremB_one (P : Poly d) (m N : ℕ)
    (hN : 3 ≤ N) (hcut : M_N N ≤ (m:ℤ)) (hP : P.IsHomogeneous m)
    (hPN : P.support.card ≤ N) (hcase : ComparableOrMonomial P N) :
    BHNorm P m ≤ polydiscSup P := by
  have hc := (cutoff_iff N m hN).mp hcut
  have hm3 := CutoffDegree.three_le_degree hN hc
  have hm : 0 < m := by omega
  apply (bhNorm_le_iff P m hm).mpr
  rcases hcase with hsmall | ⟨a, ha, b, hb, hne, hmax, _, hcmp⟩
  · exact (MainPolynomial.equality_small_support P m hm hsmall).le
  · exact MainPolynomial.comparable_polynomial P m N hm3 hP hPN hN hc
      a b ha hb hne hmax hcmp

/-- Repeated maximum modulus is a particular case of comparability. -/
theorem repeated_max_comparable (P : Poly d) (N : ℕ) (hN : 3 ≤ N)
    (a b : NatExp d) (ha : a ∈ P.support) (hb : b ∈ P.support)
    (hne : b ≠ a) (heq : ‖P.coeff a‖ = ‖P.coeff b‖)
    (hmax : ∀ j ∈ P.support, ‖P.coeff j‖ ≤ ‖P.coeff a‖) :
    ComparableOrMonomial P N := by
  refine Or.inr ⟨a, ha, b, hb, hne, hmax, ?_, ?_⟩
  · intro j hj _
    rw [← heq]
    exact hmax j hj
  · have hN1 : (1:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N-1 by omega)
    have hp := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hN1 (by norm_num : (0:ℝ) ≤ 3/2)
    rw [Real.one_rpow] at hp
    change (1:ℝ) ≤ Real.rpow ((N-1:ℕ):ℝ) (3/2) at hp
    have hk : (1:ℝ) ≤ 4 * Real.rpow ((N-1:ℕ):ℝ) (3/2) := by linarith
    rw [heq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (norm_nonneg (P.coeff b))

/-- B(1)'s uniform constant one is optimal for its entire class. -/
theorem theoremB_one_optimal (d m N : ℕ) (hd : 1 ≤ d)
    (hN : 3 ≤ N) (hcut : M_N N ≤ (m:ℤ)) :
    IsLeast {C : ℝ | ∀ P : Poly d, P.IsHomogeneous m → P ≠ 0 →
      P.support.card ≤ N → ComparableOrMonomial P N →
      BHNorm P m ≤ C * polydiscSup P} 1 := by
  have hm : 0 < m := by
    have := CutoffDegree.three_le_degree hN ((cutoff_iff N m hN).mp hcut)
    omega
  refine ⟨?_, ?_⟩
  · intro P hP _ hPN hcase
    simpa only [one_mul] using theoremB_one P m N hN hcut hP hPN hcase
  · intro C hC
    let a : NatExp d := Finsupp.single ⟨0, by omega⟩ m
    let P : Poly d := MvPolynomial.monomial a 1
    have ha : a.degree = m := Finsupp.degree_single _ _
    have hs : P.support = {a} := by simp [P, MvPolynomial.support_monomial]
    have hP : P.IsHomogeneous m := MvPolynomial.isHomogeneous_monomial _ ha
    have h0 : P ≠ 0 := MvPolynomial.support_nonempty.mp (by rw [hs]; simp)
    have hsmall : P.support.card ≤ 1 := by rw [hs]; simp
    have hEq := (bhNorm_eq_iff P m hm).mpr
      (MainPolynomial.equality_small_support P m hm hsmall)
    have hp := polydisc_pos P m hP h0
    have h := hC P hP h0 (hsmall.trans (by omega)) (Or.inl hsmall)
    rw [hEq] at h
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right hn hp
    exact (not_lt_of_ge h) (by simpa only [one_mul] using hlt)

end BHProgressions.PublishedTheorems

#print axioms BHProgressions.PublishedTheorems.cutoff_iff
#print axioms BHProgressions.PublishedTheorems.progressionFree_iff
#print axioms BHProgressions.PublishedTheorems.bhNorm_eq_sqrt
#print axioms BHProgressions.PublishedTheorems.bhNorm_le_iff
#print axioms BHProgressions.PublishedTheorems.bhNorm_eq_iff
#print axioms BHProgressions.PublishedTheorems.theoremA_one
#print axioms BHProgressions.PublishedTheorems.theoremA_two
#print axioms BHProgressions.PublishedTheorems.D_eq_one_iff
#print axioms BHProgressions.PublishedTheorems.theoremA_three
#print axioms BHProgressions.PublishedTheorems.theoremB_one
#print axioms BHProgressions.PublishedTheorems.repeated_max_comparable

#print axioms BHProgressions.PublishedTheorems.theoremB_one_optimal
