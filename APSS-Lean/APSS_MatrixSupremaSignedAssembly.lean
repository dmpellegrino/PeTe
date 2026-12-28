module
public import APSS_MatrixSupremaExtras

public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

def matrixSignComplement (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun σ i := !(σ i)
  invFun σ i := !(σ i)
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

/-- Concrete signed-copy power inequality, with the exact factor 2^h.
No integrability or measurability hypotheses on the suprema are assumed. -/
theorem matrix_signed_copy_power_estimate {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    (∫ w, (matrixCopySup p q X w)^h ∂(μ.prod μ)) ≤
      (2:ℝ)^h * ((∑ σ, ∫ ω, (matrixSignedSup p q (fun i j => X i j ω) σ)^h ∂μ) /
        (2:ℝ)^m) := by
  have hq0 : 0 < q := by linarith
  let F : (Fin m → Bool) → Ω → ℝ := fun σ ω => matrixSignedSup p q (fun i j => X i j ω) σ
  let H := matrixCopySup p q X
  let P := matrixSignedCopySup p q X
  have hF0 (σ : Fin m → Bool) (ω : Ω) : 0 ≤ F σ ω := matrixSignedSup_nonneg hp hq0 _ σ
  have hP0 (σ : Fin m → Bool) (w : Ω × Ω) : 0 ≤ P σ w :=
    matrixSignedCopySup_nonnegative hp hq0 X σ w
  have S := symmetrization_signed_power μ (matrixSignComplement m) F H P h hh hF0 hP0
    (matrixSignedSup_moment_integrable hp hq hh μ X hX hi)
    (matrixSignedCopySup_moment_integrable hp hq hh μ X hX hi)
    (fun σ => matrixSignedCopySup_law hp hq0.le μ X hX hind σ h)
    (fun σ w => matrixSignedPairSup_le hp hq0 (fun i j => X i j w.1) (fun i j => X i j w.2) σ)
  simpa [F,H,Fintype.card_fun] using S

#print axioms matrixSignComplement
#print axioms matrix_signed_copy_power_estimate
end APSS
