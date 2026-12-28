import APSS_GridSubgaussian

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Convert the positive even Lp bound to the corresponding even-power
integral. The zero exponent is dealt with using the probability measure. -/
theorem subgaussian_of_even_norms {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → ℝ) (hU : Measurable U)
    (a : ℝ) (ha : 0 ≤ a) (hUi : Integrable U μ) (hmean : ∫ w, U w ∂μ = 0)
    (hnorm : ∀ k : ℕ, 0 < k →
      MemLp U (ENNReal.ofReal (2*(k:ℝ))) μ ∧
      lpNorm U (ENNReal.ofReal (2*(k:ℝ))) μ ≤ a*Real.sqrt (2*(k:ℝ))) :
    HasSubgaussianMGF U ⟨8*a^2,by positivity⟩ μ := by
  have H (k : ℕ) : Integrable (fun w => (U w)^(2*k)) μ ∧
      (∫ w, (U w)^(2*k) ∂μ) ≤ (2*(k:ℝ)*a^2)^k := by
    by_cases hk : k = 0
    · subst k
      simp [Measure.real]
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have hr0 : 0 < 2*(k:ℝ) := by positivity
      obtain ⟨hm,hn⟩ := hnorm k hk0
      have hi := (integrable_norm_rpow_iff hU.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top).2 hm
      have hp (w : Ω) : ‖U w‖ ^ (ENNReal.ofReal (2*(k:ℝ))).toReal = (U w)^(2*k) := by
        rw [ENNReal.toReal_ofReal hr0.le,Real.norm_eq_abs,← Nat.cast_ofNat (R := ℝ),
          ← Nat.cast_mul,Real.rpow_natCast]
        simp only [pow_mul,sq_abs]
      have hi' : Integrable (fun w => (U w)^(2*k)) μ := hi.congr (Filter.Eventually.of_forall hp)
      refine ⟨hi',?_⟩
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr0)
        ENNReal.ofReal_ne_top hU.aestronglyMeasurable] at hn
      simp_rw [hp,ENNReal.toReal_ofReal hr0.le] at hn
      have hJ : 0 ≤ ∫ w, (U w)^(2*k) ∂μ := integral_nonneg fun w => by rw [pow_mul]; positivity
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg hJ _) hn hr0.le
      rw [← Real.rpow_mul hJ,inv_mul_cancel₀ hr0.ne',Real.rpow_one] at hh
      refine hh.trans_eq ?_
      rw [← Nat.cast_ofNat (R := ℝ),← Nat.cast_mul,Real.rpow_natCast,pow_mul,mul_pow,
        Real.sq_sqrt (by positivity)]
      congr 1
      ring
  exact subgaussian_of_even_moments μ U hU a hUi hmean (fun k => (H k).1) (fun k => (H k).2)

/-- The concrete centered Gaussian block difference is sub-Gaussian,
with variance proxy proportional to beta squared times the logarithmic
size bound. -/
theorem gaussian_grid_block_subgaussian {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (S : Finset (Fin m)) {L : ℝ} (hL : 1 ≤ L)
    (hsize : (S.card:ℝ) ≤ Real.exp L) :
    let V := fun w : GSpace d =>
      absMaxOn S (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      absMaxOn S (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let β := absMaxOn S (rowSquare A (fun j => y j-x j))
    HasSubgaussianMGF (fun w => V w-∫ u, V u ∂stdGaussianE d)
      ⟨128*(Real.exp 1)^2*β^2*L,by positivity⟩ (stdGaussianE d) := by
  intro V β
  let μ := stdGaussianE d
  let a := 4*Real.exp 1*β*Real.sqrt L
  let U := fun w => V w-∫ u, V u ∂μ
  have hβ : 0 ≤ β := absMaxOn_nonneg _ _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hV : Measurable V := (measurable_absMaxOn _ _ (fun i _ => by fun_prop)).sub
      (measurable_absMaxOn _ _ (fun i _ => by fun_prop))
  have hU : Measurable U := hV.sub measurable_const
  have hVi : Integrable V μ := by
    have H := gaussian_grid_block_centered_norm A x y e he S (s := 1) (by norm_num) hL hsize
    exact memLp_one_iff_integrable.mp (by simpa using H.1)
  have hUi : Integrable U μ := hVi.sub (integrable_const _)
  have hmean : ∫ w, U w ∂μ = 0 := by
    dsimp [U]
    rw [integral_sub hVi (integrable_const _),integral_const]
    simp [Measure.real]
  have hnorm (k : ℕ) (hk : 0 < k) :
      MemLp U (ENNReal.ofReal (2*(k:ℝ))) μ ∧
      lpNorm U (ENNReal.ofReal (2*(k:ℝ))) μ ≤ a*Real.sqrt (2*(k:ℝ)) := by
    have hk' : 1 ≤ 2*(k:ℝ) := by
      have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    obtain ⟨hi,hb⟩ := gaussian_grid_block_centered_norm A x y e he S hk' hL hsize
    change MemLp V _ μ at hi
    refine ⟨hi.sub (memLp_const _),hb.trans_eq ?_⟩
    dsimp [a]
    change 4*Real.exp 1*β*Real.sqrt (2*(k:ℝ)*L) = _
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*(k:ℝ))]
    ring
  have H := subgaussian_of_even_norms μ U hU a ha hUi hmean hnorm
  convert H using 1
  apply NNReal.eq
  change 128*(Real.exp 1)^2*β^2*L = 8*a^2
  dsimp [a]
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by linarith : 0 ≤ L)]
  ring

#print axioms subgaussian_of_even_norms
#print axioms gaussian_grid_block_subgaussian
end
end APSS
