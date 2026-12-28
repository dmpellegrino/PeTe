import BHProgressions.ZConcentration
import BHProgressions.ZParseval
import BHProgressions.ZTorusNorm

/-! Concrete concentration for the coefficient array on the full
multiplicative torus. The analytic norm assumptions in the earlier
finite-support reduction are supplied by exact finite-grid Parseval,
the exposed pair, and the elementary supremum lemmas. -/
open scoped BigOperators
namespace BHProgressions.ConcentrationTorus
abbrev Exponent (d : ℕ) := Fin d → ℤ

noncomputable def q {d : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ) : ℝ :=
  TorusNorm.supNorm S c TorusNorm.torusChi

theorem energy_eq_parseval {d : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ) :
    Deletion.energy S c = Parseval.energy S c := by
  unfold Deletion.energy Parseval.energy
  simp only [Complex.normSq_eq_norm_sq]

theorem pointwise_sq_le {d : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (z : Fin d → Circle) :
    Complex.normSq (Parseval.torusPolynomial S c z) ≤ (q S c)^2 := by
  change Complex.normSq (TorusNorm.evaluate S c TorusNorm.torusChi z) ≤
    (TorusNorm.supNorm S c TorusNorm.torusChi)^2
  rw [Complex.normSq_eq_norm_sq]
  have ha := TorusNorm.eval_norm_le_sup S c TorusNorm.torusChi TorusNorm.torusChi_unit z
  have hp := mul_nonneg (sub_nonneg.mpr ha)
    (add_nonneg (TorusNorm.supNorm_nonneg S c TorusNorm.torusChi TorusNorm.torusChi_unit)
      (norm_nonneg (TorusNorm.evaluate S c TorusNorm.torusChi z)))
  nlinarith

theorem parseval_bound {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hbox : Parseval.Bounded m S) : Deletion.energy S c ≤ (q S c)^2 := by
  rw [energy_eq_parseval]
  exact Parseval.energy_le_torus_bound S c hbox ((q S c)^2) (pointwise_sq_le S c)

theorem exposed_pair_bound {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hbox : Parseval.Bounded m S) (hcard : 2 ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ‖c x‖ * ‖c y‖ ≤ Deletion.deficit S c (fun T => q T c) := by
  obtain ⟨lo, hlo, hi, hhi, hne, h⟩ := Parseval.exposed_pair_torus S hbox (by omega)
  have hprod := h c ((q S c)^2) (pointwise_sq_le S c)
  have hh : ‖c hi * star (c lo)‖ = ‖c hi‖ * ‖c lo‖ := by
    rw [norm_mul]
    simp
  rw [← energy_eq_parseval, hh] at hprod
  refine ⟨hi, hhi, lo, hlo, Ne.symm hne, ?_⟩
  change ‖c hi‖ * ‖c lo‖ ≤ (q S c)^2 - Deletion.energy S c
  linarith

/-- The concentration lemma over the actual full torus supremum. -/
theorem concentration_torus {d m : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (delta : ℝ)
    (hbox : Parseval.Bounded m S) (hN : 2 ≤ S.card)
    (hE : Deletion.energy S c = 1)
    (hDelta0 : 0 ≤ delta) (hDelta1 : delta ≤ 1)
    (hDelta : (q S c)^2 - 1 ≤ delta)
    (a : Exponent d) (hmax : ∀ j ∈ S, ‖c j‖ ≤ ‖c a‖) :
    1 - ‖c a‖^2 ≤ 25 * (S.card : ℝ) * ((S.card-1 : ℕ) : ℝ) *
      Real.rpow delta ((1/2 : ℝ)^(S.card-2)) := by
  have init : Deletion.deficit S c (fun T => q T c) ≤ delta := by
    change (q S c)^2 - Deletion.energy S c ≤ delta
    rw [hE]
    exact hDelta
  apply ConcentrationAssembly.concentration_of_norm_estimates S c (fun T => q T c)
    delta hN hE
  · intro T
    exact TorusNorm.supNorm_nonneg T c TorusNorm.torusChi TorusNorm.torusChi_unit
  · intro T hsub
    exact TorusNorm.supNorm_le_l1 T c TorusNorm.torusChi TorusNorm.torusChi_unit
  · intro T hsub
    exact parseval_bound T c (fun j hj i => hbox j (hsub hj) i)
  · intro T hsub x hx
    exact TorusNorm.supNorm_erase_le T c TorusNorm.torusChi TorusNorm.torusChi_unit hx
  · intro T hsub hc
    exact exposed_pair_bound T c (fun j hj i => hbox j (hsub hj) i) hc
  · exact hDelta0
  · exact hDelta1
  · exact init
  · exact hmax

end BHProgressions.ConcentrationTorus
#print axioms BHProgressions.ConcentrationTorus.energy_eq_parseval
#print axioms BHProgressions.ConcentrationTorus.pointwise_sq_le
#print axioms BHProgressions.ConcentrationTorus.parseval_bound
#print axioms BHProgressions.ConcentrationTorus.exposed_pair_bound
#print axioms BHProgressions.ConcentrationTorus.concentration_torus
