import APSS_TheoremBWeakRankLower
import APSS_RowIndependence

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- A deterministic Hölder dual test yields column variance at least the
squared column norm, at exactly the exponent used in Theorem B. -/
theorem theoremB_column_variance_attains {m : ℕ} (a : Fin m → ℝ)
    {q : ℝ} (hq : 1 < q) (hq2 : q < 2) :
    ∃ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) ∧
      ((∑ i, |a i|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2 ≤ ∑ i, (a i*y i)^2 := by
  let r := q/(2-q)
  let v := (q/(q-1))/2
  have hr : 1 < r := (lt_div_iff₀ (by linarith : 0 < 2-q)).mpr (by linarith)
  have hrv : r.HolderConjugate v := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hr,?_⟩
    dsimp [r,v]
    field_simp
    ring
  obtain ⟨w,hw,he⟩ := finite_power_dual_attains (fun i=> (a i)^2) hrv
  let y : Fin m → ℝ := fun i => Real.sqrt |w i|
  have hy2 (i : Fin m) : (y i)^2 = |w i| := Real.sq_sqrt (abs_nonneg _)
  have hv2 : q/(q-1)=2*v := by dsimp [v]; ring
  have hr2 : 2*q/(2-q)=2*r := by dsimp [r]; ring
  refine ⟨y,?_ ,?_⟩
  · rw [hv2]
    have H (i : Fin m) : |y i|^(2*v) = |w i|^v := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_mul (Real.sqrt_nonneg _),Real.rpow_two,hy2]
    simpa only [H] using hw
  · rw [hr2,← Real.rpow_two,← Real.rpow_mul (by positivity),
      show 1/(2*r)*2=1/r by field_simp]
    have H (i : Fin m) : |a i^2|^r = |a i|^(2*r) := by
      rw [abs_pow,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
    simp only [H] at he
    rw [←he]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow,hy2]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)

/-- Weak ranked column lower estimate with an absolute constant. -/
theorem theoremB_L_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (hq2 : q < 2) :
    gaussianMaxLowerConstant*rankedColumnNorm (2*q/(2-q)) A ≤
      ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  classical
  let μ := stdGaussianE (m*n)
  let b : Fin n → ℝ := fun j => (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q)))
  let F : GSpace (m*n) → ℝ := fun z => matrixOperator p q (gaussianMatrix A z)
  have hb (j : Fin n) : 0 ≤ b j := by dsimp [b]; positivity
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := Real.HolderConjugate.conjExponent hq
  choose y hy hvar using fun j : Fin n => theoremB_column_variance_attains (fun i=>A i j) hq hq2
  let r : Fin n → ℝ := fun j=>Real.sqrt (∑ i, (A i j*y j i)^2)
  have hr (j : Fin n) : b j ≤ r j := by
    have H := Real.sqrt_le_sqrt (hvar j)
    rw [Real.sqrt_sq (hb j)] at H
    exact H
  have hr0 (j : Fin n) : 0 ≤ r j := Real.sqrt_nonneg _
  let e := fun (j : Fin n) (i : Fin m) (z : GSpace (m*n))=>z (finProdFinEquiv (i,j))
  have he (j : Fin n) (i : Fin m) : Measurable (e j i) := by dsimp [e]; fun_prop
  have hindE : iIndepFun (fun ji : Fin n × Fin m => e ji.1 ji.2) μ :=
    (stdGaussianE_coord_independent (m*n)).precomp
      (fun ji kj h=>Prod.ext (congrArg Prod.snd (finProdFinEquiv.injective h)) (congrArg Prod.fst (finProdFinEquiv.injective h)))
  have hindCol := independent_entries_independent_rows μ e he hindE
  let g : Fin n → GSpace (m*n) → ℝ :=
    fun j z=>∑ i, (A i j*y j i/r j)*e j i z
  have hg (j : Fin n) : Measurable (g j) :=
    Finset.measurable_sum _ fun i _=>measurable_const.mul (he j i)
  have hind : iIndepFun g μ := hindCol.comp
    (fun j (z : Fin m → ℝ)=>∑ i, (A i j*y j i/r j)*z i)
    (fun j=>Finset.measurable_sum _ fun i _=>measurable_const.mul (measurable_pi_apply i))
  have hlaw (j : Fin n) (hj : 0 < b j) : μ.map (g j) = gaussianReal 0 1 := by
    have hri : 0 < r j := hj.trans_le (hr j)
    have hi : iIndepFun (e j) μ := hindE.precomp (g := fun i=>(j,i))
      (fun i k h=>congrArg Prod.snd h)
    have hLaw (i : Fin m) : μ.map (e j i) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
    have H := gaussian_weighted_sum_map hi hLaw (fun i=>A i j*y j i/r j)
    dsimp only [g]
    rw [H]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    change (∑ i, (A i j*y j i/r j)^2) = 1
    simp only [div_pow,← Finset.sum_div]
    have hs : (r j)^2 = ∑ i, (A i j*y j i)^2 := Real.sq_sqrt (by positivity)
    rw [← hs,div_self (by positivity)]
  have hF0 (z : GSpace (m*n)) : 0 ≤ F z := matrixOperator_nonneg hp hq0 _
  have hFi : Integrable F μ := gaussianMatrix_operator_integrable A hp hq.le
  have hdom (j : Fin n) (z : GSpace (m*n)) : b j*|g j z| ≤ F z := by
    by_cases hj : b j=0
    · rw [hj,zero_mul]; exact hF0 z
    have hbpos : 0 < b j := lt_of_le_of_ne (hb j) (Ne.symm hj)
    have hrpos : 0 < r j := hbpos.trans_le (hr j)
    let x : Fin n → ℝ := fun k=>if k=j then 1 else 0
    have hx : ∑ k, |x k|^p ≤ 1 := by
      simp [x,Real.zero_rpow hp.ne',apply_ite]
    have H := massBilinear_le_operator (gaussianMatrix A z) hp hqv x (y j) hx (hy j)
    have H' : |∑ i, A i j*y j i*e j i z| ≤ F z := by
      unfold massBilinear at H
      have E : (∑ k, ∑ i, gaussianMatrix A z i k * x k * y j i) =
          ∑ i, A i j*y j i*e j i z := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp [x,e,gaussianMatrix,apply_ite,mul_comm,mul_left_comm,mul_assoc]
      rw [E] at H
      exact H
    have hG : r j*g j z = ∑ i, A i j*y j i*e j i z := by
      dsimp [g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hrpos.ne']
    calc
      _ ≤ r j*|g j z| := mul_le_mul_of_nonneg_right (hr j) (abs_nonneg _)
      _ = |r j*g j z| := by rw [abs_mul,abs_of_nonneg (hr0 j)]
      _ ≤ F z := by rw [hG]; exact H'
  exact gaussian_weighted_rank_lower μ b hb g hg hind hlaw F hFi hF0 hdom

#print axioms theoremB_column_variance_attains
#print axioms theoremB_L_lower
end
end APSS
