import APSS_RankedWeightedAssembly
import APSS_RankedWeightConstruction
open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

def rankedGaussianK : ℝ := Real.sqrt (2+Real.log (4*Real.exp 1)/Real.log 2)
def rankedGaussianC : ℝ :=
  256*Real.exp 1*(gaussianUniformConstant*(2+rankedGaussianK*Real.sqrt 20)+3*rankedGaussianK)+150

theorem rankedGaussianK_pos : 0 < rankedGaussianK := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hn : 0 ≤ Real.log (4*Real.exp 1) := Real.log_nonneg (by linarith)
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold rankedGaussianK
  apply Real.sqrt_pos.2
  linarith [div_nonneg hn hd.le]

theorem rankedGaussian_normalized {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hRank : weakRankValue (fun j => (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q)))) ≤ 1) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
       rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2)) := by
  let s := 2*q/(2-q)
  let b : Fin n → ℝ := fun j => (∑ i, |A i j|^s)^(1/s)
  let e := (gridSort b).toEmbedding
  let B : Fin m → Fin n → ℝ := fun i j => A i (e j)
  have hq : 1 < q := hp.trans_le hpq
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hd1 : gridSquareFunctionSup p q B ≤ 1 :=
    (rankedNear_square_compress_mono A B (Function.Embedding.refl _) e hpt.left_pos hqv.left_pos (fun _ _ => le_rfl)).trans hD1
  have hd2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => B i j) ≤ 1 :=
    (rankedNear_square_compress_mono (fun j i => A i j) (fun j i => B i j) e (Function.Embedding.refl _)
      hqv.right_pos hpt.right_pos (fun _ _ => le_rfl)).trans hD2
  have hc := rankedFar_column_mass B hpt.left_pos hqv.left_pos hd1
  have hr := rankedFar_column_mass (fun j i => B i j) hqv.right_pos hpt.right_pos hd2
  obtain ⟨μ,ν,hμ,hν,hm,_,hseed,hμineq,hνineq⟩ := rankedWeight_manuscript B hc hr
  have hμm : ∑ i, μ i ≤ 1 := by
    have : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun _ _ => (hν _).le
    linarith
  have hνm : ∑ j, ν j ≤ 1 := by
    have : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun _ _ => (hμ _).le
    linarith
  have hb : ∀ j, 0 ≤ b j := fun j => Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have hweak (j : Fin n) : b (e j)*Real.sqrt (Real.log ((j.val:ℝ)+2)) ≤ 1 :=
    ((weakRank_rearrangement b hb).2 j).trans hRank
  have hweakB (j : Fin n) : ((∑ i, |B i j|^s)^(1/s))^2*weakLogWeight (ν j) ≤ rankedGaussianK^2 := by
    have hj : (2:ℝ) ≤ (j.val:ℝ)+2 := by
      have hh : 0 ≤ (j.val:ℝ) := by positivity
      linarith
    have H := weakRankedColumn_log_product (hν j) hj (hseed j) (hb (e j)) (hweak j)
    change b (e j)^2*weakLogWeight (ν j) ≤ _
    have hK := rankedGaussianK_pos
    unfold rankedGaussianK at hK ⊢
    rw [Real.sq_sqrt (Real.sqrt_pos.mp hK).le]
    exact H
  have H := (rankedGaussian_weighted_bound hd B μ ν hp hpq hq2 rankedGaussianK_pos hμ hν hμm hνm
    hμineq hνineq hd1 hd2 hweakB).2
  exact (rankedNear_gaussian_compress_le A (Function.Embedding.refl _) e
    (fun i _ hi => False.elim (hi ⟨i,rfl⟩))
    (fun _ j hj => False.elim (hj ((gridSort b).surjective j)))
    hpt.left_pos hqv.lt.le).trans H

#print axioms rankedGaussianK_pos
#print axioms rankedGaussian_normalized
end
end APSS
