import APSS_TheoremAEndpoints
import APSS_TheoremBInfinityInput
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace APSS
noncomputable section

/-- The remaining infinite-input exponent case of Theorem A, by duality. -/
theorem theoremA_infinity_upper {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(max 2 q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(max 2 q) ∂μ) ≤ K^(max 2 q)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixFromInfinity q (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (max 2 q)) μ ≤
      C*K*(matrixDualOne q (fun j i => A i j) + matrixDualSup 1 (q/(q-1)) A) := by
  let p := q/(q-1)
  have hp : 1 < p := by
    dsimp [p]
    exact (lt_div_iff₀ (by linarith : 0<q-1)).mpr (by linarith)
  have hpq : p/(p-1) = q := by
    have E : p-1 = 1/(q-1) := by
      dsimp [p]
      field_simp [show q-1 ≠ 0 by linarith] <;> ring
    rw [E]
    dsimp [p]
    field_simp [show q-1 ≠ 0 by linarith]
  have hpq' : (1-1/p)⁻¹ = q := by
    have H : 1-1/p = q⁻¹ := by
      dsimp [p]
      field_simp [show q ≠ 0 by linarith, show q-1 ≠ 0 by linarith] <;> ring
    rw [H, inv_inv]
  have hr : absorptionExponent p 1 = max 2 q := by
    simp only [absorptionExponent, div_one, hpq']
  obtain ⟨C,hC,H⟩ := theoremA_qone hp
  refine ⟨C,hC,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hc
  have hind' : iIndepFun (fun ij : Fin n × Fin m => Z ij.2 ij.1) μ :=
    hind.precomp (Equiv.prodComm (Fin n) (Fin m)).injective
  have HH := H n m Ω μ (fun j i => A i j) (fun j i => Z i j) K hK
    (fun j i => hm i j) hind'
    (fun j i => by rw [hr]; exact hi i j)
    (fun j i => by rw [hr]; exact hZ i j)
    (fun j i => hc i j)
  rw [hr, hpq, matrixDOne, add_comm (matrixDualSup 1 p A)] at HH
  simp_rw [matrixFromInfinity_dual _ hq]
  exact HH

#print axioms theoremA_infinity_upper

end
end APSS
