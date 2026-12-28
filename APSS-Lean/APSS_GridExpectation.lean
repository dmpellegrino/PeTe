import APSS_GridEnvelopeApplication

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem absMaxOn_insert_eq {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset ι)
    (z : ι → ℝ) :
    absMaxOn (insert i S) z = max |z i| (absMaxOn S z) := by
  unfold absMaxOn
  rw [Finset.sup_insert]
  change (((max (|z i|).toNNReal (S.sup fun j => (|z j|).toNNReal)) : ℝ≥0):ℝ) = _
  rw [NNReal.coe_max,Real.coe_toNNReal _ (abs_nonneg _)]

theorem absMaxOn_continuous {ι : Type*} [Fintype ι] (S : Finset ι) :
    Continuous (fun z : ι → ℝ => absMaxOn S z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [absMaxOn_empty] using (continuous_const : Continuous (fun _ : ι → ℝ => (0:ℝ)))
  | insert i S hi ih =>
    simp only [absMaxOn_insert_eq]
    exact ((continuous_apply i).abs).max ih

theorem gridAverageMax_continuous {m b : ℕ} :
    Continuous (fun z : Fin m → ℝ => gridAverageMax (b := b) z) := by
  unfold gridAverageMax blockMaxSum
  exact continuous_const.mul (continuous_finsetSum _ fun π _ =>
    continuous_finsetSum _ fun h _ => absMaxOn_continuous (gridBlock π h))

theorem gridTopSum_continuous {m : ℕ} (b : ℕ) :
    Continuous (gridTopSum (m := m) b) := by
  classical
  let T := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ b)
  change Continuous (fun z : Fin m → ℝ =>
    ((T.sup fun S => (∑ i ∈ S, |z i|).toNNReal : ℝ≥0):ℝ))
  induction T using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0:ℝ)))
  | insert S T hS ih =>
    simp only [Finset.sup_insert,NNReal.coe_max]
    have H (z : Fin m → ℝ) : ((∑ i ∈ S, |z i|).toNNReal : ℝ) = ∑ i ∈ S, |z i| :=
      Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    simp_rw [H]
    exact (continuous_finsetSum _ fun i _ => (continuous_apply i).abs).max ih

theorem gridMatrixVector_measurable {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (w : Fin n → ℝ) :
    Measurable (gridMatrixVector A e w) := by
  unfold gridMatrixVector
  exact measurable_pi_iff.mpr (fun i => by fun_prop)

theorem gridMatrixVector_independent {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (w : Fin n → ℝ) :
    iIndepFun (fun i z => gridMatrixVector A e w z i) (stdGaussianE d) := by
  let g := fun i j (z : GSpace d) => z (e (i,j))
  have H := independent_entries_independent_rows (stdGaussianE d) g
    (fun i j => by dsimp [g]; fun_prop) ((stdGaussianE_coord_independent d).precomp he)
  exact H.comp (fun i (z : Fin n → ℝ) => ∑ j, A i j*w j*z j) (fun i => by fun_prop)

theorem gridMatrixVector_coord_law {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (w : Fin n → ℝ) (i : Fin m) :
    (stdGaussianE d).map (fun z => gridMatrixVector A e w z i) =
      gaussianReal 0 ⟨(rowSquare A w i)^2,sq_nonneg _⟩ := by
  have hind : iIndepFun (fun j : Fin n => fun z : GSpace d => z (e (i,j))) (stdGaussianE d) :=
    (stdGaussianE_coord_independent d).precomp (fun a b hab => congrArg Prod.snd (he hab))
  have H := gaussian_weighted_sum_map hind (fun j => stdGaussianE_coord_law d (e (i,j)))
    (fun j => A i j*w j)
  unfold gridMatrixVector
  rw [H]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_sum]
  exact (rowSquare_sq A w i).symm

def gridScaleGaussian {m : ℕ} (s : Fin m → ℝ) (z : GSpace m) : Fin m → ℝ :=
  fun i => s i*z i

theorem gridScaleGaussian_measurable {m : ℕ} (s : Fin m → ℝ) :
    Measurable (gridScaleGaussian s) := by
  unfold gridScaleGaussian
  exact measurable_pi_iff.mpr (fun i => by fun_prop)

theorem gridScaleGaussian_coord_law {m : ℕ} (s : Fin m → ℝ) (i : Fin m) :
    (stdGaussianE m).map (fun z => gridScaleGaussian s z i) = gaussianReal 0 ⟨(s i)^2,sq_nonneg _⟩ := by
  unfold gridScaleGaussian
  rw [show (fun z : GSpace m => s i*z i) = (fun x : ℝ => s i*x) ∘ (fun z : GSpace m => z i) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussianE_coord_law,
    gaussianReal_map_const_mul,mul_zero,mul_one]
  rfl

/-- The whole output vector has the law of independent Gaussians scaled by the row standard deviations. -/
theorem gridMatrixVector_law {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (w : Fin n → ℝ) :
    (stdGaussianE d).map (gridMatrixVector A e w) =
      (stdGaussianE m).map (gridScaleGaussian (rowSquare A w)) := by
  have H₁ := (gridMatrixVector_independent A e he w).map_fun_eq_pi_map
    (fun i => ((measurable_pi_iff.mp (gridMatrixVector_measurable A e w)) i).aemeasurable)
  have Hind : iIndepFun (fun i z => gridScaleGaussian (rowSquare A w) z i) (stdGaussianE m) :=
    (stdGaussianE_coord_independent m).comp (fun i x => rowSquare A w i*x) (fun i => by fun_prop)
  have H₂ := Hind.map_fun_eq_pi_map
    (fun i => ((measurable_pi_iff.mp (gridScaleGaussian_measurable (rowSquare A w))) i).aemeasurable)
  change (stdGaussianE d).map (gridMatrixVector A e w) = _
  rw [show (stdGaussianE d).map (gridMatrixVector A e w) = _ from H₁,
    show (stdGaussianE m).map (gridScaleGaussian (rowSquare A w)) = _ from H₂]
  simp_rw [gridMatrixVector_coord_law A e he w,gridScaleGaussian_coord_law]

theorem gridMatrixVector_coord_integrable {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (w : Fin n → ℝ) (i : Fin m) :
    Integrable (fun z => gridMatrixVector A e w z i) (stdGaussianE d) := by
  have H := (memLp_id_gaussianReal (μ := 0) (v := ⟨(rowSquare A w i)^2,sq_nonneg _⟩) 1).integrable (by simp)
  rw [← gridMatrixVector_coord_law A e he w i] at H
  exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable id _) ((measurable_pi_iff.mp
    (gridMatrixVector_measurable A e w)) i).aemeasurable).mp H

theorem gridTopSum_le_sum {m : ℕ} (b : ℕ) (w : Fin m → ℝ) :
    gridTopSum b w ≤ ∑ i, |w i| :=
  gridTopSum_le _ _ fun S _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => abs_nonneg _)

theorem gridGaussianTop_integrable {d m n : ℕ} (b : ℕ) (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (w : Fin n → ℝ) :
    Integrable (fun z => gridTopSum b (gridMatrixVector A e w z)) (stdGaussianE d) := by
  have H := integrable_finsetSum Finset.univ
    (fun i _ => (gridMatrixVector_coord_integrable A e he w i).abs)
  apply H.mono' ((gridTopSum_continuous b).measurable.comp (gridMatrixVector_measurable A e w)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    change ‖gridTopSum b (gridMatrixVector A e w z)‖ ≤ _
    rw [Real.norm_of_nonneg (gridTopSum_nonneg _ _)]
    exact gridTopSum_le_sum _ _

theorem gridRowSquare_mono {m n : ℕ} (A : Fin m → Fin n → ℝ) (u w : Fin n → ℝ)
    (h : ∀ i, |u i| ≤ |w i|) (i : Fin m) :
    rowSquare A u i ≤ rowSquare A w i := by
  unfold rowSquare
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [← sq_abs (A i j*u j),← sq_abs (A i j*w j),abs_mul,abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)) 2

/-- Coupling the two output laws through the same independent standard Gaussians
gives the expectation comparison for all coordinatewise contractions. -/
theorem gridGaussianF_expectation_le_top {d m n : ℕ} {b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (u w : Fin n → ℝ) (h : ∀ i, |u i| ≤ |w i|) {L : ℝ} (hL : 1 ≤ L) (hm : (m:ℝ) ≤ Real.exp L) :
    (∫ z, gridGaussianF b A e u z ∂stdGaussianE d) ≤
      ∫ z, gridTopSum b (gridMatrixVector A e w z) ∂stdGaussianE d := by
  let F := fun z : Fin m → ℝ => gridAverageMax (b := b) z
  let T := gridTopSum (m := m) b
  have hFm : Measurable F := gridAverageMax_continuous.measurable
  have hTm : Measurable T := (gridTopSum_continuous b).measurable
  have hu := gridGaussianF_integrable hb A e he u hL hm
  have hw := gridGaussianTop_integrable b A e he w
  have hu' : Integrable (fun z => F (gridScaleGaussian (rowSquare A u) z)) (stdGaussianE m) := by
    apply (integrable_map_measure hFm.aestronglyMeasurable (gridScaleGaussian_measurable _).aemeasurable).mp
    rw [← gridMatrixVector_law A e he u]
    exact (integrable_map_measure hFm.aestronglyMeasurable (gridMatrixVector_measurable A e u).aemeasurable).mpr hu
  have hw' : Integrable (fun z => T (gridScaleGaussian (rowSquare A w) z)) (stdGaussianE m) := by
    apply (integrable_map_measure hTm.aestronglyMeasurable (gridScaleGaussian_measurable _).aemeasurable).mp
    rw [← gridMatrixVector_law A e he w]
    exact (integrable_map_measure hTm.aestronglyMeasurable (gridMatrixVector_measurable A e w).aemeasurable).mpr hw
  change (∫ z, F (gridMatrixVector A e u z) ∂stdGaussianE d) ≤ _
  have he1 : (∫ z, F (gridMatrixVector A e u z) ∂stdGaussianE d) =
      ∫ z, F (gridScaleGaussian (rowSquare A u) z) ∂stdGaussianE m := by
    rw [← integral_map (gridMatrixVector_measurable A e u).aemeasurable hFm.aestronglyMeasurable,
      gridMatrixVector_law A e he u,
      integral_map (gridScaleGaussian_measurable _).aemeasurable hFm.aestronglyMeasurable]
  have he2 : (∫ z, T (gridMatrixVector A e w z) ∂stdGaussianE d) =
      ∫ z, T (gridScaleGaussian (rowSquare A w) z) ∂stdGaussianE m := by
    rw [← integral_map (gridMatrixVector_measurable A e w).aemeasurable hTm.aestronglyMeasurable,
      gridMatrixVector_law A e he w,
      integral_map (gridScaleGaussian_measurable _).aemeasurable hTm.aestronglyMeasurable]
  change _ ≤ ∫ z, T (gridMatrixVector A e w z) ∂stdGaussianE d
  rw [he1,he2]
  apply integral_mono hu' hw'
  intro z
  apply (gridAverageMax_mono _ _ ?_).trans (gridAverageMax_le_gridTopSum hb _)
  intro i
  unfold gridScaleGaussian
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ rowSquare A u i from Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ rowSquare A w i from Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (gridRowSquare_mono A u w h i) (abs_nonneg _)

#print axioms absMaxOn_insert_eq
#print axioms absMaxOn_continuous
#print axioms gridAverageMax_continuous
#print axioms gridTopSum_continuous
#print axioms gridMatrixVector_measurable
#print axioms gridMatrixVector_independent
#print axioms gridMatrixVector_coord_law
#print axioms gridScaleGaussian_measurable
#print axioms gridScaleGaussian_coord_law
#print axioms gridMatrixVector_law
#print axioms gridMatrixVector_coord_integrable
#print axioms gridTopSum_le_sum
#print axioms gridGaussianTop_integrable
#print axioms gridRowSquare_mono
#print axioms gridGaussianF_expectation_le_top
end
end APSS
