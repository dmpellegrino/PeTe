import BHProgressions.WitnessAssembly
import BHProgressions.ZZZZPolynomialTransfer

/-! The three-term progression witness from Lemma 2.1 works not just
at the homogeneous BH exponent, but at every real exponent 1 ≤ p < 2.
The proof below actually holds for every 0 < p < 2. -/

namespace BHProgressions.GeneralWitness

open PolynomialBridge

/-- A specific sufficiently small parameter; its (2-p)-th power is 1/4. -/
noncomputable def generalEpsilon (p : ℝ) : ℝ :=
  Real.rpow (1/4 : ℝ) (1/(2-p))

theorem generalEpsilon_pos (p : ℝ) : 0 < generalEpsilon p :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem generalEpsilon_rpow (p : ℝ) (hp : p < 2) :
    (generalEpsilon p)^(2-p) = (1/4 : ℝ) := by
  unfold generalEpsilon
  change ((1/4 : ℝ)^(1/(2-p)))^(2-p) = _
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  rw [show 1/(2-p)*(2-p) = 1 by field_simp [show 2-p ≠ 0 by linarith],
    Real.rpow_one]

/-- The coefficient mass exceeds the exact maximum squared norm.
Positivity and monotonicity of rpow suffice, with no limiting argument. -/
theorem coefficient_mass_strict (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    1 + 4 * generalEpsilon p ^ 2 <
      Real.rpow (1 + 2 * Real.rpow (generalEpsilon p) p) (2/p) := by
  let e := generalEpsilon p
  have he : 0 < e := generalEpsilon_pos p
  have heP : 0 < e^p := Real.rpow_pos_of_pos he _
  have he2 : e^2 = e^p * (1/4) := by
    calc
      _ = e^(2:ℝ) := (Real.rpow_natCast e 2).symm
      _ = e^(p+(2-p)) := by rw [show p+(2-p) = (2:ℝ) by ring]
      _ = e^p * (1/4) := by rw [Real.rpow_add he, generalEpsilon_rpow p hp2]
  have hexp : (1:ℝ) ≤ 2/p := (le_div_iff₀ hp0).mpr (by linarith)
  change 1+4*e^2 < (1+2*e^p)^(2/p)
  have hb : 1 ≤ 1+2*e^p := by linarith
  calc
    _ < 1+2*e^p := by linarith
    _ ≤ _ := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hb hexp)

/-- An actual homogeneous polynomial with exactly the three specified
monomials, attaining its closed-polydisc maximum and violating the
constant-one inequality at every exponent 0 < p < 2. -/
theorem progression_polynomial_obstruction_general
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a c b : ι →₀ ℕ) (m : ℕ) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : MvPolynomial ι ℂ,
      P.IsHomogeneous m ∧ P.support = {a,c,b} ∧
      IsGreatest (Set.range fun z : Polydisc ι =>
        Complex.normSq (evalOnPolydisc P z)) (1+4*generalEpsilon p^2) ∧
      1+4*generalEpsilon p^2 < coefficientNormSq P p := by
  let e := generalEpsilon p
  obtain ⟨hHom, hSupport, hDelta, hCoeff⟩ :=
    homogeneous_progression_data a c b e p m (generalEpsilon_pos p)
      hmid hbc ha hc hb
  refine ⟨witnessP a c b e, hHom, hSupport, ?_, ?_⟩
  · constructor
    · obtain ⟨z, hz⟩ := Witness.progressionEval_attained (intExponent c) (delta c b) hDelta e
      refine ⟨torusToPolydisc z, ?_⟩
      change Complex.normSq (evalOnPolydisc (witnessP a c b e) (torusToPolydisc z)) = 1+4*e^2
      rw [evalOnPolydisc_witness_torus a c b e hmid z]
      exact hz
    · rintro _ ⟨z, rfl⟩
      exact PolydiscBound.witnessP_polydisc_bound a c b e hmid z.val z.property
  · rw [hCoeff]
    exact coefficient_mass_strict p hp0 hp2

open PolynomialTransfer

/-- Exact passage from attained squared maximum to the ordinary
polydisc supremum, using the same norm definition as Theorem A. -/
theorem polydiscSup_sq_of_isGreatest {d : ℕ} (P : Poly d) (M : ℝ) (hM : 0 ≤ M)
    (h : IsGreatest (Set.range fun z : Polydisc (Fin d) =>
      Complex.normSq (evalOnPolydisc P z)) M) :
    (polydiscSup P)^2 = M := by
  have hs : IsGreatest (Set.range fun z : Polydisc (Fin d) =>
        ‖evalOnPolydisc P z‖) (Real.sqrt M) := by
    constructor
    · obtain ⟨z, hz⟩ := h.1
      refine ⟨z, ?_⟩
      change Complex.normSq (evalOnPolydisc P z) = M at hz
      change ‖evalOnPolydisc P z‖ = Real.sqrt M
      rw [Complex.normSq_eq_norm_sq] at hz
      rw [← hz, Real.sqrt_sq (norm_nonneg _)]
    · rintro _ ⟨z, rfl⟩
      have hz := h.2 (show _ ∈ Set.range (fun z : Polydisc (Fin d) =>
        Complex.normSq (evalOnPolydisc P z)) from ⟨z, rfl⟩)
      change Complex.normSq (evalOnPolydisc P z) ≤ M at hz
      rw [Complex.normSq_eq_norm_sq] at hz
      calc
        ‖evalOnPolydisc P z‖ = Real.sqrt (‖evalOnPolydisc P z‖^2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hz
  unfold polydiscSup
  rw [hs.csSup_eq, Real.sq_sqrt hM]

/-- Lemma 2.1, in the article's range 1 ≤ p < 2, stated for the true
closed-polydisc supremum and the actual support. -/
theorem progression_obstruction_at_p {d : ℕ}
    (a c b : NatExp d) (m : ℕ) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : Poly d, P.IsHomogeneous m ∧ P.support = {a,c,b} ∧
      (polydiscSup P)^2 = 1+4*generalEpsilon p^2 ∧
      (polydiscSup P)^2 < coefficientNormSq P p := by
  obtain ⟨P, hHom, hSupport, hMax, hStrict⟩ :=
    progression_polynomial_obstruction_general a c b m p (by linarith) hp2
      hmid hbc ha hc hb
  have hsq := polydiscSup_sq_of_isGreatest P _ (by positivity) hMax
  exact ⟨P, hHom, hSupport, hsq, hsq ▸ hStrict⟩

end BHProgressions.GeneralWitness

#print axioms BHProgressions.GeneralWitness.generalEpsilon_pos
#print axioms BHProgressions.GeneralWitness.generalEpsilon_rpow
#print axioms BHProgressions.GeneralWitness.coefficient_mass_strict
#print axioms BHProgressions.GeneralWitness.progression_polynomial_obstruction_general
#print axioms BHProgressions.GeneralWitness.polydiscSup_sq_of_isGreatest
#print axioms BHProgressions.GeneralWitness.progression_obstruction_at_p
