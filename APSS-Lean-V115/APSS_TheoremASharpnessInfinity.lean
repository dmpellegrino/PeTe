import APSS_TheoremASharpnessQOne
import APSS_TheoremBInfinityInput
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

def SharpUniformInfinity (q u C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → Ω → ℝ),
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^u) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^u ∂μ) = 1) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    (∫ ω, matrixFromInfinity q (fun i j => A i j * Z i j ω) ∂μ) ≤
      C*(matrixDualOne q (fun j i => A i j) + matrixDualSup 1 (q/(q-1)) A)

theorem theoremA_sharp_infinity {q u C : ℝ} (hq : 1 < q) (hu : 0 < u) (hC : 0 ≤ C)
    (H : SharpUniformInfinity q u C) : max 2 q ≤ u := by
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
  have H' : SharpUniformQOne p u C := by
    intro n Ω _ μ _ A Z hm hind hi hn hc
    have hind' : iIndepFun (fun ij : Fin n × Fin n => Z ij.2 ij.1) μ :=
      hind.precomp (Equiv.prodComm (Fin n) (Fin n)).injective
    have HH := H n Ω μ (fun i j => A j i) (fun i j => Z j i)
      (fun i j => hm j i) hind' (fun i j => hi j i) (fun i j => hn j i) (fun i j => hc j i)
    simp_rw [matrixFromInfinity_dual _ hq] at HH
    rw [matrixDOne,hpq,add_comm]
    exact HH
  simpa only [hpq'] using theoremA_sharp_qone hp hu hC H'

#print axioms theoremA_sharp_infinity
end
end APSS
