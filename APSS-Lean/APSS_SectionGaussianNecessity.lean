import APSS_SectionRankedSufficient

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Positive universal first absolute Gaussian moment. -/
theorem sectionGaussian_absMean_pos : 0 < gaussianMomentFactor 1 := by
  have H := integrable_rpow_abs_of_integrable_exp_mul (μ := gaussianReal 0 1)
    one_ne_zero (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))
    (by norm_num : 0 ≤ (1:ℝ))
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by simpa only [Real.rpow_one] using H
  unfold gaussianMomentFactor
  simp only [one_div,inv_one,Real.rpow_one]
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg x) hi).mpr
  have hS : Function.support (fun x : ℝ => |x|) = {0}ᶜ := by ext x; simp [Function.support]
  rw [hS]
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

/-- Every bilinear test's standard deviation is at most its operator mean
divided by the first absolute Gaussian moment. -/
theorem sectionGaussian_energy_mean {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1) :
    Real.sqrt (∑ i, ∑ j, (A i j)^2*(x j)^2*(y i)^2)*gaussianMomentFactor 1 ≤
      ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let μ := stdGaussianE (m*n)
  let b : Fin m × Fin n → ℝ := fun ij => A ij.1 ij.2*x ij.2*y ij.1
  let g := fun (ij : Fin m×Fin n) (z : GSpace (m*n)) => z (finProdFinEquiv ij)
  have hind := (stdGaussianE_coord_independent (m*n)).precomp
    (finProdFinEquiv.injective : Function.Injective (finProdFinEquiv : Fin m×Fin n ≃ Fin (m*n)))
  have hg : ∀ ij, μ.map (g ij) = gaussianReal 0 1 := fun ij => stdGaussianE_coord_law _ _
  have hi := gaussian_weighted_power_integrable hind hg b (p := 1) (by norm_num)
  have H := gaussian_weighted_power_integral hind hg b 1 (by norm_num)
  simp only [Real.rpow_one] at hi H
  have He : (∑ ij : Fin m×Fin n, (b ij)^2) = ∑ i, ∑ j, (A i j)^2*(x j)^2*(y i)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    ring
  have hdom (z : GSpace (m*n)) : |∑ ij, b ij*g ij z| ≤ matrixOperator p q (gaussianMatrix A z) := by
    change |∑ ij, A ij.1 ij.2*x ij.2*y ij.1*z (finProdFinEquiv ij)| ≤ _
    rw [gaussianBilinear_eq]
    exact massBilinear_le_operator _ hp hqv x y hx hy
  have Hmean := integral_mono hi (gaussianMatrix_operator_integrable A hp hqv.lt.le) hdom
  rw [H,He] at Hmean
  simpa [gaussianMomentFactor] using Hmean

/-- A positive operator mean supplies its own uniform relative Lipschitz
constant. -/
theorem sectionGaussian_mean_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (M : ℝ) (hM : 0 < M)
    (hmean : (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ M) :
    LipschitzWith ⟨M/gaussianMomentFactor 1,by positivity [sectionGaussian_absMean_pos]⟩
      (fun z => matrixOperator p q (gaussianMatrix A z)) := by
  apply rankedNear_operator_lipschitz A hp hqv
  intro x hx y hy
  have H := (sectionGaussian_energy_mean A hp hqv x y hx hy).trans hmean
  have H' := (le_div_iff₀ sectionGaussian_absMean_pos).mpr H
  have H'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2
  rw [Real.sq_sqrt (by positivity)] at H''
  exact H''

/-- A fixed high quantile bounds the mean of every finite Gaussian matrix
norm, uniformly in both dimensions. -/
theorem sectionGaussian_quantile_mean {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q v K : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hK : 0 ≤ K)
    (hprob : Real.exp (-(gaussianMomentFactor 1)^2/8) <
      (stdGaussianE (m*n) {z | matrixOperator p q (gaussianMatrix A z) ≤ K}).toReal) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ 2*K := by
  let μ := stdGaussianE (m*n)
  let f := fun z => matrixOperator p q (gaussianMatrix A z)
  let M := ∫ z, f z ∂μ
  change M ≤ 2*K
  by_contra! hbad
  have hM : 0 < M := by linarith
  let σ : ℝ≥0 := ⟨M/gaussianMomentFactor 1,by positivity [sectionGaussian_absMean_pos]⟩
  have hσ : 0 < σ := by
    change 0 < M/gaussianMomentFactor 1
    exact div_pos hM sectionGaussian_absMean_pos
  have hlip : LipschitzWith σ f := sectionGaussian_mean_lipschitz A hp hqv M hM le_rfl
  have H := GaussianLipConcen.gaussian_lipschitz_concentration_one_sided hd hσ hlip.neg
    (M/2) (by positivity)
  change (μ {z | M/2 ≤ -f z - ∫ v, -f v ∂μ}).toReal ≤
      Real.exp (-(M/2)^2/(2*(σ:ℝ)^2)) at H
  rw [integral_neg] at H
  have hsub : {z | f z ≤ K} ⊆ {z | M/2 ≤ -f z - -M} := by
    intro z hz
    change f z ≤ K at hz
    change M/2 ≤ -f z - -M
    linarith
  have hp' : (μ {z | f z ≤ K}).toReal ≤ (μ {z | M/2 ≤ -f z - -M}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have E : -(M/2)^2/(2*(σ:ℝ)^2) = -(gaussianMomentFactor 1)^2/8 := by
    change -(M/2)^2/(2*(M/gaussianMomentFactor 1)^2) = _
    field_simp
    <;> ring
  rw [E] at H
  exact (not_lt_of_ge (hp'.trans H)) hprob

/-- An almost surely finite nonnegative random variable has a finite
threshold exceeding every probability strictly below one. -/
theorem sectionGaussian_finite_quantile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ≥0∞)
    (hZ : Measurable Z) (hfin : ∀ᵐ ω ∂μ, Z ω < ⊤)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ K : ℕ, ENNReal.ofReal c < μ {ω | Z ω ≤ ENNReal.ofReal (K:ℝ)} := by
  let E := fun K : ℕ => {ω | Z ω ≤ ENNReal.ofReal (K:ℝ)}
  have hm : Monotone E := fun N K hNK ω hω =>
    (show Z ω ≤ ENNReal.ofReal (N:ℝ) from hω).trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hNK))
  have heq : (⋃ K, E K) = {ω | Z ω < ⊤} := by
    ext ω
    simp only [mem_iUnion,mem_setOf_eq,E]
    constructor
    · rintro ⟨K,hK⟩
      exact hK.trans_lt ENNReal.ofReal_lt_top
    · intro hω
      obtain ⟨K,hK⟩ := exists_nat_gt (Z ω).toReal
      refine ⟨K,?_⟩
      rw [← ENNReal.ofReal_toReal hω.ne]
      exact ENNReal.ofReal_le_ofReal hK.le
  have Hmeasure : μ (⋃ K, E K) = 1 := by
    rw [heq]
    have HH := (ae_iff_measure_eq (measurableSet_lt hZ measurable_const).nullMeasurableSet).mp hfin
    simpa using HH
  rw [hm.measure_iUnion] at Hmeasure
  have hlt : ENNReal.ofReal c < ⨆ K, μ (E K) := by
    rw [Hmeasure]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hc ENNReal.one_ne_top).mpr (by simpa using hc1)
  exact lt_iSup_iff.mp hlt

/-- Necessity of the uniform finite Gaussian first-moment bound in Theorem C:
almost sure boundedness controls all finite-section expectations. -/
theorem sectionGaussian_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C := by
  let Z := fun ω => infiniteSectionNorm (fun i j => A i j*g i j ω) p q
  have hZ : Measurable Z := infiniteSectionNorm_measurable _ hp hqv.left_pos
    (fun i j => measurable_const.mul (hg i j))
  let c := Real.exp (-(gaussianMomentFactor 1)^2/8)
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sectionGaussian_absMean_pos])
  obtain ⟨K,hK⟩ := sectionGaussian_finite_quantile μ Z hZ hfin hc.le hc1
  refine ⟨2*(K:ℝ),by positivity,?_⟩
  intro N
  by_cases hN : N=0
  · subst N
    have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
      funext i; exact Fin.elim0 i
    simp_rw [E,matrixOperator_zero hp hqv,integral_zero]
    positivity
  · let B : Fin N → Fin N → ℝ := fun i j => A i j
    let F : Ω → GSpace (N*N) := fun ω =>
      (EuclideanSpace.equiv (Fin (N*N)) ℝ).symm
        (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
    have hF := sectionGaussian_law μ g hg hind hlaw N
    change Measurable F ∧ μ.map F = stdGaussianE (N*N) at hF
    let f := fun z => matrixOperator p q (gaussianMatrix B z)
    have hf : Measurable f := matrixOperator_measurable hp hqv.left_pos
      (fun i j z => gaussianMatrix B z i j) (gaussianMatrix_measurable B)
    have E : ∀ ω, f (F ω) = matrixOperator p q (fun (i j : Fin N) => A i j*g i j ω) := by
      intro ω
      have EE : gaussianMatrix B (F ω) = (fun (i j : Fin N) => A i j*g i j ω) := by
        funext i j
        change A i j*g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.val
          (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2.val ω = A i j*g i j ω
        rw [Equiv.symm_apply_apply]
      exact congrArg (matrixOperator p q) EE
    have hs : {ω | Z ω ≤ ENNReal.ofReal (K:ℝ)} ⊆ F ⁻¹' {z | f z ≤ (K:ℝ)} := by
      intro ω hω
      change f (F ω) ≤ (K:ℝ)
      rw [E]
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg K)).mp
        ((le_iSup (fun n : ℕ => ENNReal.ofReal (matrixOperator p q
          (fun (i j : Fin n) => A i j*g i j ω))) N).trans hω)
    let Q : Set (GSpace (N*N)) := {z | f z ≤ (K:ℝ)}
    have hQ : MeasurableSet Q := measurableSet_le hf measurable_const
    have Hmap : μ (F ⁻¹' Q) = stdGaussianE (N*N) Q :=
      (Measure.map_apply hF.1 hQ).symm.trans (congrArg (fun ν : Measure (GSpace (N*N)) => ν Q) hF.2)
    have H : ENNReal.ofReal c < stdGaussianE (N*N) Q :=
      (hK.trans_le (measure_mono hs)).trans_eq Hmap
    have Hreal := (ENNReal.ofReal_lt_iff_lt_toReal hc.le (measure_ne_top _ _)).mp H
    exact sectionGaussian_quantile_mean (Nat.mul_pos (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN))
      B hp hqv (Nat.cast_nonneg K) Hreal

#print axioms sectionGaussian_absMean_pos
#print axioms sectionGaussian_energy_mean
#print axioms sectionGaussian_mean_lipschitz
#print axioms sectionGaussian_quantile_mean
#print axioms sectionGaussian_finite_quantile
#print axioms sectionGaussian_necessary
end
end APSS
