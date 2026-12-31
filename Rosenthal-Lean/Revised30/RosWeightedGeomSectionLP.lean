import RosWeightedGeomSectionUpper
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem geom_lp_section_upper (p : ℝ≥0∞) [Fact (1≤p)] (hp : 2<p.toReal) :
    ∃ C : ℝ, 0<C ∧ ∀ (k N : ℕ) (D : ℝ), 0≤D →
      ∀ V : (Fin k→ℝ) →ₗ[ℝ] (Fin N→ℝ),
      (∀ u, Real.sqrt (∑ i, (u i)^2) ≤ RosComplex.lp p (V u) ∧
        RosComplex.lp p (V u) ≤ D*Real.sqrt (∑ i, (u i)^2)) →
      (k:ℝ) ≤ C*D^2*(N:ℝ)^(2/p.toReal) := by
  obtain ⟨C,hC,h⟩ := geom_section_upper p hp
  refine ⟨C,hC,?_⟩
  intro k N D hD V hV
  have he (u : Fin k→ℝ) : X p (fun _ : Fin N => 0) (V u)=RosComplex.lp p (V u) := by
    simp [X]; exact norm_nonneg _
  have hh := h k N (fun _=>0) D hD V (fun u=>by rw [he]; exact hV u)
  simpa using hh

/-- The section transfers through a distortion-two embedding of X, hence
its dimension to the p/2 power is a lower bound for the target dimension. -/
theorem geom_section_embedding_lower (p : ℝ≥0∞) [Fact (1≤p)] (hp : 2<p.toReal) :
    ∃ C : ℝ, 0<C ∧ ∀ (k n N : ℕ) (w : Fin n→ℝ),
      ∀ V : (Fin k→ℝ) →ₗ[ℝ] (Fin n→ℝ),
      (∀ u, Real.sqrt (∑ i, (u i)^2) ≤ X p w (V u) ∧
        X p w (V u) ≤ 2*Real.sqrt (∑ i, (u i)^2)) →
      Fits p (K:=ℝ) w 2 N → (k:ℝ)^(p.toReal/2)≤C*N := by
  obtain ⟨C,hC,h⟩ := geom_lp_section_upper p hp
  refine ⟨(C*4^2)^(p.toReal/2),by positivity,?_⟩
  intro k n N w V hV hf
  obtain ⟨a,ha,T,hT⟩ := hf
  let S := a⁻¹ • (T.comp V)
  have hnorm (u : Fin k→ℝ) : RosComplex.lp p (S u)=a⁻¹*RosComplex.lp p (T (V u)) := by
    change ‖(WithLp.equiv p (Fin N→ℝ)).symm (a⁻¹ • T (V u))‖ = _
    change ‖a⁻¹ • (WithLp.equiv p (Fin N→ℝ)).symm (T (V u))‖ = _
    rw [norm_smul]
    simp [RosComplex.lp,abs_of_pos ha]
  have hS (u : Fin k→ℝ) :
      Real.sqrt (∑ i, (u i)^2) ≤ RosComplex.lp p (S u) ∧
      RosComplex.lp p (S u) ≤ 4*Real.sqrt (∑ i, (u i)^2) := by
    rw [hnorm,le_inv_mul_iff₀ ha,inv_mul_le_iff₀ ha]
    constructor
    · exact (mul_le_mul_of_nonneg_left (hV u).1 ha.le).trans (hT (V u)).1
    · have hh := mul_le_mul_of_nonneg_left (hV u).2 (show 0≤a*2 by positivity)
      exact (hT (V u)).2.trans (by nlinarith)
  have hh := h k N 4 (by norm_num) S hS
  have hp0 : 0<p.toReal := by linarith
  have hh' := Real.rpow_le_rpow (Nat.cast_nonneg k) hh (show 0≤p.toReal/2 by positivity)
  rw [Real.mul_rpow (by positivity : 0≤C*4^2) (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N),show 2/p.toReal*(p.toReal/2)=1 by field_simp,Real.rpow_one] at hh'
  exact hh'

#print axioms geom_lp_section_upper
#print axioms geom_section_embedding_lower
end
end RosWeighted
