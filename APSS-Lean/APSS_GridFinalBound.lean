import APSS_GridAssembly

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

def gridAbsoluteConstant : ℝ := gridVarianceConstant/2+7

/-- The full grid estimate with deterministic column energy and square-function
bounds. The two matrices are evaluated on the same Gaussian coordinates. -/
theorem gaussian_grid_operator_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q t v L K D1 D2 : ℝ}
    (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 1 ≤ L) (hK : 0 < K) (hD : (5:ℝ)*((max m n:ℕ):ℝ) ≤ Real.exp L)
    (hlog : 1+Real.log ((max m n:ℕ):ℝ) ≤ L)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2)
    (hrow : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ D1^q)
    (htrans : ∀ y : Fin m → ℝ, (∑ i, |y i|^v ≤ 1) → ∑ j, (rowSquare (fun j i => A i j) y j)^t ≤ D2^t) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        4*Real.exp 1*(D1+gaussianMomentFactor t*D2+gridAbsoluteConstant*K*L^2) := by
  let N := max m n
  have hN : 0 < N := hm.trans_le (le_max_left _ _)
  let e : Fin m × Fin n → Fin (m*n) := finProdFinEquiv
  let et : Fin n × Fin m → Fin (m*n) := fun ji => e (ji.2,ji.1)
  have he : Function.Injective e := finProdFinEquiv.injective
  have het : Function.Injective et := by
    intro a b hab
    have H := he hab
    exact Prod.ext (congrArg Prod.snd H) (congrArg Prod.fst H)
  obtain ⟨W,hWi,hWn,hWe,hW⟩ := gridGaussian_assembly hN (le_max_left m n) (le_max_right m n) A e he hL hK hD hcol
  have hvt := (mass_conjugate_parameters hpt hqv hpq hq2).1
  have hpp := hpt.left_pos
  have htt := hpt.right_pos
  have hpp2 : p < 2 := hpq.trans_lt hq2
  have hhalf : (1/2:ℝ) ≤ 1/p := (div_le_div_iff_of_pos_left one_pos (by norm_num) hpp).2 hpp2.le
  have hlt : 1/p < 1 := (div_lt_iff₀ hpp).2 (by linarith [hpt.lt])
  have hi : 1/p + 1/t = 1 := by simpa [one_div] using hpt.inv_add_inv_eq_one
  have hrec : 1/(1-1/p) = t := by
    rw [show 1-1/p = 1/t by linarith]
    field_simp
  let a := Real.exp 1*(D1+gaussianMomentFactor t*D2)
  let b := Real.exp 1*K*L^2
  have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (add_nonneg hD1 (mul_nonneg (gaussianMomentFactor_nonneg _) hD2))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have H := gaussianGrid_operator_integral (le_max_left m n) (le_max_right m n) hN hpt.lt.le hqv A W hWi hWn
    (c := gridAbsoluteConstant) hWe ha hb (a := a) (b := b) ?_
  · refine ⟨H.1,H.2.trans_eq ?_⟩
    dsimp [a,b]
    ring
  · intro x y hx hy hxp hyv z
    have hx' := lp_ball_coord_le_one p hpp x hxp
    have hy' := lp_ball_coord_le_one v hqv.right_pos y hyv
    have Hmean := gridWeightedTop_two_means A e et he het x y hpt hqv hq2.le hD1 hD2 hxp hyv
      (hrow x hxp) (htrans y hyv)
    change gridMeanSum A e x y + gridMeanSum (fun j i => A i j) et y x ≤ _ at Hmean
    have hxt : (∑ j, |x j|^(1/(1/p))) ≤ 1 := by simpa [one_div] using hxp
    have hyt := gridPowerBall_mono y hqv.right_pos hvt hyv
    have hyt' : (∑ j, |y j|^(1/(1-1/p))) ≤ 1 := by rwa [hrec]
    have Hdouble := gridDoubleWeight_le_log x y hhalf hlt hxt hyt'
    change gridDoubleWeight x y ≤ _ at Hdouble
    have Hgrid := hW x y hx hy hx' hy' z
    change Real.exp (-1)*|gridBilinear (gaussianMatrix A z) x y| ≤ _ at Hgrid
    have Herror := mul_le_mul_of_nonneg_left (Hdouble.trans hlog) (show 0 ≤ W z*K*L from
      mul_nonneg (mul_nonneg (hWn z) hK.le) (by linarith))
    have Hfinal : Real.exp (-1)*|gridBilinear (gaussianMatrix A z) x y| ≤
        D1+gaussianMomentFactor t*D2+W z*K*L^2 := by
      exact Hgrid.trans (by linarith only [Hmean,Herror])
    have H := mul_le_mul_of_nonneg_left Hfinal (Real.exp_pos 1).le
    rw [← mul_assoc,← Real.exp_add,show (1:ℝ)+(-1)=0 by ring,Real.exp_zero,one_mul] at H
    exact H.trans_eq (by dsimp [a,b]; ring)

/-- The residual estimate required by the normalized uniform reduction. -/
theorem gaussian_grid_residual_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (henergy : ∀ j, Real.sqrt (∑ i, (A i j)^2) ≤ L^(-2:ℝ))
    (hrow : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1)
    (htrans : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        (4*Real.exp 1*(3+16*gridAbsoluteConstant))*Real.sqrt (p/(p-1)) := by
  let t := p/(p-1)
  let v := q/(q-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent (hp.trans_le hpq)).2 rfl
  have ht := (mass_conjugate_parameters hpt hqv hpq hq2).2.2.2.2
  obtain ⟨hL',hD,hlog,hparam⟩ := gridResidual_parameters hL hsize
  have hK : 0 < L^(-2:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hcol (j : Fin n) : ∑ i, (A i j)^2 ≤ (L^(-2:ℝ))^2 := by
    have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (henergy j) 2
    rwa [Real.sq_sqrt (by positivity)] at H
  obtain ⟨hi,he⟩ := gaussian_grid_operator_bound hm hn A hpt hqv hpq hq2 hL' hK hD hlog
    (D1 := 1) (D2 := 1) (by norm_num) (by norm_num) hcol
    (fun x hx => by simpa using hrow x hx) (fun y hy => by simpa [t,v] using htrans y hy)
  refine ⟨hi,he.trans ?_⟩
  have hγ := gaussianMomentFactor_le_two_sqrt (s := t) (by linarith : 1 ≤ t)
  have hc : 0 ≤ gridAbsoluteConstant := by unfold gridAbsoluteConstant gridVarianceConstant; positivity
  have hR : 1 ≤ Real.sqrt t := by
    have H := Real.sqrt_le_sqrt (show 1 ≤ t by linarith)
    simpa using H
  have hprod : gridAbsoluteConstant*L^(-2:ℝ)*(L+4)^2 ≤ 16*gridAbsoluteConstant := by
    calc
      _ = gridAbsoluteConstant*((L+4)^2*L^(-2:ℝ)) := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hparam hc]
  change _ ≤ (4*Real.exp 1*(3+16*gridAbsoluteConstant))*Real.sqrt t
  have H : 1 + gaussianMomentFactor t*1 + gridAbsoluteConstant*L^(-2:ℝ)*(L+4)^2 ≤
      (3+16*gridAbsoluteConstant)*Real.sqrt t := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hR)]
  nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ 4*Real.exp 1 by positivity)]

#print axioms gaussian_grid_operator_bound
#print axioms gaussian_grid_residual_bound
end
end APSS
