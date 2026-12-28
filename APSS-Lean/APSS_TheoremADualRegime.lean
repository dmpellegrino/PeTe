import APSS_TheoremAClosedRegime
import APSS_MassDuality

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem theoremA_bilinear_operator_bound {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : ∑ j, |x j|^p ≤ 1)
    (hy : ∑ i, |y i|^v ≤ 1) :
    |massBilinear M x y| ≤ matrixOperator p q M := by
  have H : |massBilinear M x y| ≤ (∑ i, |∑ j, M i j*x j|^q)^(1/q) := by
    rw [massBilinear,Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |∑ j, M i j*x j|) (fun i => |y i|) hqv
    simp only [abs_abs] at H
    refine H.trans (mul_le_of_le_one_right (by positivity) ?_)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, |y i|^v)
      hy (div_nonneg zero_le_one hqv.right_pos.le)
  refine H.trans ?_
  unfold matrixOperator
  apply Real.rpow_le_rpow (by positivity) _ (div_nonneg zero_le_one hqv.left_pos.le)
  exact le_csSup (matrixPowerSup_bdd hp hqv.left_pos.le M) ⟨⟨x,hx⟩,rfl⟩

theorem theoremA_operator_dual {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q s t : ℝ} (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t) :
    matrixOperator p q M = matrixOperator t s (fun j i => M i j) := by
  have H {m n : ℕ} (M : Fin m → Fin n → ℝ) {p q s t : ℝ}
      (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t) :
      matrixOperator p q M ≤ matrixOperator t s (fun j i => M i j) := by
    apply matrixOperator_le_of_massBilinear M hps.left_pos hqt (matrixOperator_nonneg hqt.right_pos hps.right_pos _)
    intro x y hx hy
    have HE : massBilinear M x y = massBilinear (fun j i => M i j) y x := by
      unfold massBilinear
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [HE]
    exact theoremA_bilinear_operator_bound _ hqt.right_pos hps.symm y x hy hx
  exact le_antisymm (H M hps hqt) (H (fun j i => M i j) hqt.symm hps.symm)

theorem theoremA_absorptionExponent_dual {p q s t : ℝ}
    (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t) :
    absorptionExponent t s = absorptionExponent p q := by
  unfold absorptionExponent
  congr 2
  have H1 := hps.inv_add_inv_eq_one
  have H2 := hqt.inv_add_inv_eq_one
  simp only [one_div]
  linarith

theorem theoremA_large_q {p q : ℝ} (hqp : q < p) (hq2 : 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω)) (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A+matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  have hq1 : 1 < q := by linarith
  have hp1 := hq1.trans hqp
  let s := p/(p-1)
  let t := q/(q-1)
  have hps : p.HolderConjugate s := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqt : q.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  have hst : s < t := (div_lt_div_iff₀ (by linarith : 0<p-1) (by linarith : 0<q-1)).2 (by nlinarith)
  have ht2 : t ≤ 2 := (div_le_iff₀ (by linarith : 0<q-1)).2 (by linarith)
  obtain ⟨C,hC,H⟩ := theoremA_small_p hps.symm.lt hst ht2
  refine ⟨C,hC,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hcenter
  have hr := theoremA_absorptionExponent_dual hps hqt
  have hindT : iIndepFun (fun ij : Fin n × Fin m => Z ij.2 ij.1) μ :=
    iIndepFun.precomp (g := fun ij : Fin n × Fin m => (ij.2,ij.1))
      (by intro a b h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) hind
  have HT := H n m Ω μ (fun j i => A i j) (fun j i => Z i j) K hK
    (fun j i => hm i j) hindT (fun j i => by rw [hr]; exact hi i j)
    (fun j i => by rw [hr]; exact hZ i j) (fun j i => hcenter i j)
  have hs : s/(s-1) = p := (Real.holderConjugate_iff_eq_conjExponent hps.symm.lt).1 hps.symm |>.symm
  have ht : t/(t-1) = q := (Real.holderConjugate_iff_eq_conjExponent hqt.symm.lt).1 hqt.symm |>.symm
  rw [hr, hs, ht] at HT
  simp only [matrixDOne] at HT
  rw [show (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω)) =
      (fun ω => matrixOperator t s (fun j i => A i j*Z i j ω)) from funext fun ω => theoremA_operator_dual _ hps hqt]
  rw [matrixDOne,add_comm]
  exact HT

#print axioms theoremA_bilinear_operator_bound
#print axioms theoremA_operator_dual
#print axioms theoremA_absorptionExponent_dual
#print axioms theoremA_large_q
end
end APSS
