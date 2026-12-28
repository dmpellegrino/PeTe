module
public import APSS_MatrixSupremaPairs
import all APSS_RademacherMoments

public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

@[expose] noncomputable def matrixCopySup {Ω : Type*} {m n : ℕ}
    (p q : ℝ) (X : Fin m → Fin n → Ω → ℝ) (w : Ω × Ω) : ℝ :=
  matrixPairSup p q (fun _ => 1) (fun i => (fun j => X i j w.1, fun j => X i j w.2))

@[expose] noncomputable def matrixSignedCopySup {Ω : Type*} {m n : ℕ}
    (p q : ℝ) (X : Fin m → Fin n → Ω → ℝ) (σ : Fin m → Bool) (w : Ω × Ω) : ℝ :=
  matrixPairSup p q (fun i => radSign (σ i))
    (fun i => (fun j => X i j w.1, fun j => X i j w.2))

theorem matrixSignedCopySup_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) (σ : Fin m → Bool) :
    Integrable (fun w => (matrixSignedCopySup p q X σ w)^h) (μ.prod μ) := by
  have hq0 : 0 < q := by linarith
  let F : (Fin m → Bool) → Ω → ℝ := fun s ω => matrixSignedSup p q (fun i j => X i j ω) s
  have hF0 (s : Fin m → Bool) (ω : Ω) : 0 ≤ F s ω := matrixSignedSup_nonneg hp hq0 _ s
  have hf := (matrixSignedSup_moment_integrable hp hq hh μ X hX hi σ).comp_fst μ
  have hg := (matrixSignedSup_moment_integrable hp hq hh μ X hX hi (fun i => !(σ i))).comp_snd μ
  have hm : Measurable (matrixSignedCopySup p q X σ) := matrixPairSup_measurable hp hq0.le _ X hX
  refine ((hf.add hg).const_mul ((2:ℝ)^(h-1))).mono'
    (hm.pow measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have hP0 : 0 ≤ matrixSignedCopySup p q X σ w := matrixPairSup_nonneg hp hq0 _ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hP0 _)]
  have hb := matrixSignedPairSup_le hp hq0 (fun i j => X i j w.1) (fun i j => X i j w.2) σ
  refine (Real.rpow_le_rpow hP0 hb (by linarith)).trans ?_
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨F σ w.1, hF0 σ w.1⟩ : NNReal)
    (⟨F (fun i => !(σ i)) w.2, hF0 _ _⟩ : NNReal) hh

theorem matrixCopySup_eq_allSigns {Ω : Type*} {m n : ℕ} (p q : ℝ)
    (X : Fin m → Fin n → Ω → ℝ) :
    matrixCopySup p q X = matrixSignedCopySup p q X (fun _ => true) := by
  funext w
  simp [matrixCopySup, matrixSignedCopySup, radSign]

theorem matrixCopySup_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Integrable (fun w => (matrixCopySup p q X w)^h) (μ.prod μ) := by
  rw [matrixCopySup_eq_allSigns]
  exact matrixSignedCopySup_moment_integrable hp hq hh μ X hX hi _

theorem matrixCopySup_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Integrable (matrixCopySup p q X) (μ.prod μ) := by
  have hq0 : 0 < q := by linarith
  have hm : Measurable (matrixCopySup p q X) := matrixPairSup_measurable hp hq0.le _ X hX
  have h0 (w : Ω × Ω) : 0 ≤ matrixCopySup p q X w := matrixPairSup_nonneg hp hq0 _ _
  have H := matrixCopySup_moment_integrable hp hq hh μ X hX hi
  have H' : Integrable (fun w => ‖matrixCopySup p q X w‖^h) (μ.prod μ) := by
    simpa only [Real.norm_of_nonneg (h0 _)] using H
  have H'' := integrable_norm_rpow_of_le hm.aestronglyMeasurable
    (by norm_num : (0:ℝ) ≤ 1) (show 0 ≤ h by linarith) hh H'
  simpa only [Real.rpow_one, Real.norm_of_nonneg (h0 _)] using H''

/-- The row-swap lemma negates for true, whereas radSign true is positive. -/
theorem matrixSignedCopySup_law {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (σ : Fin m → Bool) (h : ℝ) :
    (∫ w, (matrixSignedCopySup p q X σ w)^h ∂(μ.prod μ)) =
      ∫ w, (matrixCopySup p q X w)^h ∂(μ.prod μ) := by
  have H := row_signed_supremum_law μ X hX hind
    (fun (_ : Fin m) (x : MatrixTestBall n p) v => matrixRowPower q v x.val)
    (matrixRowSupremum_measurable hp hq) (fun i => !(σ i)) h
  have hs (i : Fin m) (a b : ℝ) :
      (if !(σ i) then -(a-b) else a-b) = radSign (σ i)*(a-b) := by
    cases σ i <;> simp [radSign]
  simp_rw [hs] at H
  simpa only [matrixSignedCopySup, matrixCopySup, matrixPairSup, one_mul] using H

#print axioms matrixCopySup
#print axioms matrixSignedCopySup
#print axioms matrixSignedCopySup_moment_integrable
#print axioms matrixCopySup_eq_allSigns
#print axioms matrixCopySup_moment_integrable
#print axioms matrixCopySup_integrable
#print axioms matrixSignedCopySup_law
end APSS
