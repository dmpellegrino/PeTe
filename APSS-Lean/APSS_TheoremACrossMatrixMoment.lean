import APSS_TheoremACrossMemLp

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 2000000

/-- The complete normalized stochastic square-function bound in the crossing
range, with nonzero rows and columns. -/
theorem cross_normalized_dual_moment {p q : ℝ} (hq : 1 < q) (hq2 : q < 2) (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ),
    (∀ i, ∃ j, A i j ≠ 0) → (∀ j, ∃ i, A i j ≠ 0) →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ 1) →
    lpNorm (fun ω => matrixDualSup (p/(p-1)) (q/(q-1)) (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  let a : ℝ := 1/2-1/p
  let b : ℝ := 1/q-1/2
  let s : ℝ := p/(p-1)
  let t : ℝ := q/(q-1)
  let u : ℝ := (1/q-1/p)⁻¹
  let r := absorptionExponent p q
  obtain ⟨ha,hb,hs1,hs2,ht2,hu,hr2,hur,hst,hsr,hα,hβ,hθ,hgap,hh,hbr⟩ :=
    (show 0 < a ∧ 0 < b ∧ 1 < s ∧ s < 2 ∧ 2 < t ∧
      0 < u ∧ 2 ≤ r ∧ u ≤ r ∧ s < t ∧ s < r ∧
      a*s+s/2=1 ∧ 2*b+2/t=1 ∧ 2/p+2*a=1 ∧
      (2/p)*b*u+2*a*u/q=1 ∧ (u/s).HolderConjugate (t/s) ∧ r*b ≤ 1 from cross_exact_exponents hq hq2 hp)
  have hs : 0 < s := by linarith
  have ht : 0 < t := by linarith
  have hr : 0 < r := by linarith
  obtain ⟨kL,hkL⟩ := exists_nat_ge (1/(2*b))
  obtain ⟨kW,hkW⟩ := exists_nat_ge (r/s-1)
  let CL : ℝ := (kL.factorial:ℝ)*Real.exp (Real.exp 1)
  let CW : ℝ := (kW.factorial:ℝ)*Real.exp (Real.exp 1)
  let cL := CL^b
  let cW := CW^(1/r)
  have hCL : 0 ≤ CL := by dsimp [CL]; positivity
  have hCW : 0 ≤ CW := by dsimp [CW]; positivity
  have hcL : 0 ≤ cL := Real.rpow_nonneg hCL _
  have hcW : 0 ≤ cW := Real.rpow_nonneg hCW _
  refine ⟨cL+cW,add_nonneg hcL hcW,?_⟩
  intro m n _ _ Ω _ μ _ A Z hrow hcol hm hind hi hZ
  obtain ⟨ν,hν,hνn,hweight⟩ := cross_optimal_weights A ha hb hs ht2 hst hα hβ hrow hcol
  let L : Fin m → ℝ := fun i => Real.sqrt (∑ j,(A i j)^2*(ν j)^(-2*a))
  let R : Fin m → ℝ := fun i => Real.sqrt (∑ j,(A i j)^2)
  let c : Fin m → Fin n → ℝ := fun i j => L i*(ν j)^a
  let z : Fin m → Fin n → Ω → ℝ := fun i j ω => A i j/c i j*Z i j ω
  let w : Fin m → Fin n → Ω → ℝ := fun i j ω => crossClipped (z i j ω)
  let H : Fin m → Ω → ℝ := fun i ω => ∑ j,min ((z i j ω)^2) 1
  let Y : Fin m → Fin n → Ω → ℝ := fun i j ω => c i j*w i j ω
  let W : Fin m → Fin n → Ω → ℝ := fun i j ω => c i j*crossHeavy (z i j ω)
  let U : Fin m → Ω → ℝ := fun i ω => (∑ j, |W i j ω|^s)^(1/s)
  let FL : Ω → ℝ := fun ω => (∑ i, (L i)^(1/b)*(H i ω)^(1/(2*b)))^b
  let FW : Ω → ℝ := fun ω => (∑ i, (U i ω)^u)^(1/u)
  have hZrow (i : Fin m) : iIndepFun (Z i) μ :=
    iIndepFun.precomp (g := fun j : Fin n => (i,j)) (fun j l e => congrArg Prod.snd e) hind
  have hnorm (i : Fin m) : 0 < L i ∧ (∀ j, Integrable (fun ω => (z i j ω)^2) μ) ∧
      (∑ j, ∫ ω, (z i j ω)^2 ∂μ) ≤ 1 :=
    cross_normalized_row_variance μ (A i) ν ha hr2 hν (hrow i) (Z i) (hm i) (hi i) (hZ i)
  have hL (i : Fin m) : 0 ≤ L i := (hnorm i).1.le
  have hR (i : Fin m) : 0 ≤ R i := Real.sqrt_nonneg _
  have hc (i : Fin m) (j : Fin n) : 0 < c i j := mul_pos (hnorm i).1 (Real.rpow_pos_of_pos (hν j) _)
  have hmz (i : Fin m) (j : Fin n) : Measurable (z i j) := measurable_const.mul (hm i j)
  have hindz (i : Fin m) : iIndepFun (z i) μ :=
    (hZrow i).comp (fun j x => A i j/c i j*x) (fun j => measurable_const.mul measurable_id)
  have hmH (i : Fin m) : Measurable (H i) := Finset.measurable_sum _ fun j _ => ((hmz i j).pow_const 2).min measurable_const
  have hH0 (i : Fin m) (ω : Ω) : 0 ≤ H i ω := Finset.sum_nonneg fun j _ => le_min (sq_nonneg _) zero_le_one
  have hHm (i : Fin m) : Integrable (fun ω => (H i ω)^(1/(2*b))) μ ∧
      (∫ ω, (H i ω)^(1/(2*b)) ∂μ) ≤ CL :=
    cross_clipped_row_H_moment μ (z i) (hmz i) (hindz i) (hnorm i).2.1 (hnorm i).2.2 (by positivity) kL hkL
  have hFL : MemLp FL (ENNReal.ofReal r) μ :=
    cross_light_aggregate_memLp μ L H hb hr hbr hL hH0 hmH (fun i => (hHm i).1)
  have HL := cross_light_moment_aggregate μ L H hb hr hbr hCL hL hH0 hmH
    (fun i => (hHm i).1) (fun i => (hHm i).2)
  change lpNorm FL (ENNReal.ofReal r) μ ≤ cL*(∑ i, (L i)^(1/b))^b at HL
  have hLpow (i : Fin m) : (L i)^(1/b) = (∑ j,(A i j)^2*(ν j)^(-2*a))^(1/(2*b)) := by
    dsimp [L]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)),
      show (1/2:ℝ)*(1/b)=1/(2*b) by field_simp]
  simp_rw [hLpow,hweight] at HL
  have hmW (i : Fin m) (j : Fin n) : Measurable (W i j) := measurable_const.mul (cross_heavy_measurable.comp (hmz i j))
  have hU0 (i : Fin m) (ω : Ω) : 0 ≤ U i ω := by dsimp [U]; positivity
  have hmU (i : Fin m) : Measurable (U i) :=
    (Finset.measurable_sum _ fun j _ => (continuous_abs.measurable.comp (hmW i j)).pow_const s).pow_const _
  have hUr (i : Fin m) : Integrable (fun ω => (U i ω)^r) μ ∧
      (∫ ω, (U i ω)^r ∂μ) ≤ (cW*R i)^r := by
    have HH := cross_normalized_heavy_row_bound μ (A i) ν ha hs hsr hr2 hν (hrow i)
      (Z i) (hm i) (hZrow i) (hi i) (hZ i) kW hkW
    change Integrable (fun ω => (∑ j, |W i j ω|^s)^(r/s)) μ ∧
      (∫ ω, (∑ j, |W i j ω|^s)^(r/s) ∂μ) ≤ CW*(∑ j,(A i j)^2)^(r/2) at HH
    simp_rw [U,← Real.rpow_mul (by positivity : 0 ≤ ∑ j, |W i j _|^s),show 1/s*r=r/s by ring]
    rw [Real.mul_rpow hcW (hR i),show cW^r=CW by
      dsimp [cW]; rw [← Real.rpow_mul hCW,one_div_mul_cancel hr.ne',Real.rpow_one]]
    have hRp : (R i)^r=(∑ j,(A i j)^2)^(r/2) := by
      dsimp [R]; rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/2:ℝ)*r=r/2 by ring]
    rw [hRp]
    exact HH
  have hFW : MemLp FW (ENNReal.ofReal r) μ :=
    cross_heavy_aggregate_memLp μ U hu hur hU0 hmU (fun i => (hUr i).1)
  have HW := cross_heavy_moment_aggregate μ U R hu hur hcW hU0 hR hmU (fun i => (hUr i).1) (fun i => (hUr i).2)
  change lpNorm FW (ENNReal.ofReal r) μ ≤ cW*(∑ i, (R i)^u)^(1/u) at HW
  have hRp (i : Fin m) : (R i)^u=(∑ j,(A i j)^2)^(u/2) := by
    dsimp [R]; rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/2:ℝ)*u=u/2 by ring]
  have HR := cross_row_interpolation A (show 0 < p by linarith) (show 0 < q by linarith) ha hb hu hθ hgap ν hν hνn
  rw [hweight] at HR
  simp_rw [hRp] at HW
  have hD1 := matrixDOne_nonneg (show 0 < p by linarith) (show 0 < q by linarith) A
  have hD2 := matrixDualSup_nonneg hs ht A
  let D := matrixDOne p q A+matrixDualSup s t A
  have hD : 0 ≤ D := add_nonneg hD1 hD2
  have HR' : (∑ i, (∑ j,(A i j)^2)^(u/2))^(1/u) ≤ D := by
    refine HR.trans ?_
    have H₁ := Real.rpow_le_rpow hD2 (le_add_of_nonneg_left hD1) (by positivity : 0 ≤ 2/p)
    have H₂ := Real.rpow_le_rpow hD1 (le_add_of_nonneg_right hD2) (by positivity : 0 ≤ 2*a)
    have H' := mul_le_mul H₁ H₂ (Real.rpow_nonneg hD1 _) (Real.rpow_nonneg hD _)
    change _ ≤ D^(2/p)*D^(2*a) at H'
    rwa [← Real.rpow_add_of_nonneg hD (by positivity) (by positivity),hθ,Real.rpow_one] at H'
  have HYn (ω : Ω) : matrixDualSup s t (fun i j => Y i j ω) ≤ FL ω := by
    have HH := cross_light_dual_bound ha hb hs ht hα hβ (K := 1) zero_le_one ν
      (fun j => (hν j).le) hνn L (fun i => H i ω) hL (fun i => hH0 i ω)
      (fun i j => w i j ω) (fun i => Finset.sum_le_sum fun j _ => (cross_split_scalar _).2.1)
    simpa only [Y,c,one_mul,FL] using HH
  have HWn (ω : Ω) : matrixDualSup s t (fun i j => W i j ω) ≤ FW ω := by
    have HH := cross_heavy_dual_bound hs hs2.le ht hu hh (fun i j => W i j ω)
    dsimp [FW,U]
    simp_rw [← Real.rpow_mul (by positivity : 0 ≤ ∑ j, |W _ j ω|^s),show (1/s)*u=u/s by ring]
    exact HH
  have hsplit (ω : Ω) : (fun i j => A i j*Z i j ω) = fun i j => Y i j ω+W i j ω := by
    funext i j
    dsimp [Y,W,w]
    rw [← mul_add,(cross_split_scalar _).1]
    dsimp [z]
    field_simp [(hc i j).ne']
  have hpoint (ω : Ω) : matrixDualSup s t (fun i j => A i j*Z i j ω) ≤ FL ω+FW ω := by
    rw [hsplit ω]
    exact (cross_dualSup_triangle hs1.le ht _ _).trans (add_le_add (HYn ω) (HWn ω))
  have Hnorm := lpNorm_mono_real (hFL.add hFW) (f := fun ω => matrixDualSup s t (fun i j => A i j*Z i j ω))
    (fun ω => by rw [Real.norm_of_nonneg (matrixDualSup_nonneg hs ht _)]; exact hpoint ω)
  have Hsum := lpNorm_add_le hFL (g := FW) (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ r))
  refine Hnorm.trans (Hsum.trans ?_)
  have Hright := add_le_add HL (HW.trans (mul_le_mul_of_nonneg_left HR' hcW))
  refine Hright.trans ?_
  change cL*matrixDualSup s t A+cW*D ≤ (cL+cW)*D
  nlinarith [mul_nonneg hcL hD1]

#print axioms cross_normalized_dual_moment
end
end APSS
