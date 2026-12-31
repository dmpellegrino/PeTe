import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

/-- Three point distribution on labels 0,1,2. -/
def sharpSparseWeights (ρ : ℝ) : Fin 3 → ℝ
  | 0 => ρ/2
  | 1 => ρ/2
  | _ => 1-ρ

theorem sharpSparseWeights_nonneg {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (i : Fin 3) : 0 ≤ sharpSparseWeights ρ i := by
  fin_cases i <;> simp [sharpSparseWeights] <;> linarith

def sharpSparsePMF (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (sharpSparseWeights ρ i)) (by
    rw [Fin.sum_univ_three]
    rw [← ENNReal.ofReal_add (sharpSparseWeights_nonneg h₀ h₁ 0)
      (sharpSparseWeights_nonneg h₀ h₁ 1),
      ← ENNReal.ofReal_add (add_nonneg (sharpSparseWeights_nonneg h₀ h₁ 0)
      (sharpSparseWeights_nonneg h₀ h₁ 1)) (sharpSparseWeights_nonneg h₀ h₁ 2)]
    simp [sharpSparseWeights]
    )

/-- The values supported on the three labels. -/
def sharpSparseValue (a : ℝ) : Fin 3 → ℝ
  | 0 => a
  | 1 => -a
  | _ => 0

theorem sharpSparse_integral {ρ a : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    ∫ x, sharpSparseValue a x ∂(sharpSparsePMF ρ h₀ h₁).toMeasure = 0 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [sharpSparsePMF,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (sharpSparseWeights_nonneg h₀ h₁ _), smul_eq_mul]
  simp [sharpSparseWeights,sharpSparseValue]

theorem sharpSparse_moment {ρ a u : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (hu : 0 < u) :
    ∫ x, |sharpSparseValue a x|^u ∂(sharpSparsePMF ρ h₀ h₁).toMeasure =
      ρ*|a|^u := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_three]
  simp only [sharpSparsePMF,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (sharpSparseWeights_nonneg h₀ h₁ _), smul_eq_mul]
  simp [sharpSparseWeights,sharpSparseValue, Real.zero_rpow hu.ne']
  ring

theorem sharpSparse_abs_le (a : ℝ) (x : Fin 3) :
    |sharpSparseValue a x| ≤ |a| := by
  fin_cases x <;> simp [sharpSparseValue]

/-- Actual product probability measure carrying all sparse entries
independently. -/
def sharpSparseProduct (I : Type*) [Fintype I] (ρ : ℝ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) : Measure (I → Fin 3) :=
  Measure.pi fun _ => (sharpSparsePMF ρ h₀ h₁).toMeasure

instance sharpSparseProduct_probability (I : Type*) [Fintype I] (ρ : ℝ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    IsProbabilityMeasure (sharpSparseProduct I ρ h₀ h₁) := by
  unfold sharpSparseProduct
  infer_instance

theorem sharpSparseProduct_indep (I : Type*) [Fintype I] {ρ a : ℝ}
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    iIndepFun (fun (i : I) (ω : I → Fin 3) => sharpSparseValue a (ω i))
      (sharpSparseProduct I ρ h₀ h₁) := by
  unfold sharpSparseProduct
  exact iIndepFun_pi fun _ => (Measurable.of_discrete : Measurable (sharpSparseValue a)).aemeasurable

/-- Marginal integrals on the product agree with the three-point law. -/
theorem sharpSparseProduct_integral_eval (I : Type*) [Fintype I]
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (i : I) (f : Fin 3 → ℝ) :
    ∫ ω, f (ω i) ∂(sharpSparseProduct I ρ h₀ h₁) =
      ∫ x, f x ∂(sharpSparsePMF ρ h₀ h₁).toMeasure := by
  unfold sharpSparseProduct
  let μ : I → Measure (Fin 3) := fun _ => (sharpSparsePMF ρ h₀ h₁).toMeasure
  change (∫ ω, f (ω i) ∂Measure.pi μ) = ∫ x, f x ∂μ i
  have H := measurePreserving_eval μ i
  rw [← H.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (Measurable.of_discrete : Measurable f).aestronglyMeasurable]


/-- The hit set of the three label distribution. -/
def sharpSparseHit : Set (Fin 3) := {0,1}
def sharpSparseMiss : Set (Fin 3) := {2}

theorem sharpSparse_hit_measure {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (sharpSparsePMF ρ h₀ h₁).toMeasure sharpSparseHit = ENNReal.ofReal ρ := by
  have H : sharpSparseHit = ↑({0,1} : Finset (Fin 3)) := by
    ext x
    simp [sharpSparseHit]
  rw [H]
  rw [PMF.toMeasure_apply_finset]
  simp [sharpSparsePMF, sharpSparseWeights, ← ENNReal.ofReal_add (by positivity : 0 ≤ ρ/2)
    (by positivity : 0 ≤ ρ/2)]

theorem sharpSparse_miss_measure {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (sharpSparsePMF ρ h₀ h₁).toMeasure sharpSparseMiss = ENNReal.ofReal (1-ρ) := by
  rw [sharpSparseMiss, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rfl

/-- An event specifying a single hit j among selected coordinates S
and misses at the other coordinates of S; unselected coordinates
are unconstrained. -/
def sharpSparseOneEvent {I : Type*} [DecidableEq I] (S : Finset I) (j : I) :
    Set (I → Fin 3) :=
  (S : Set I).pi fun i => if i = j then sharpSparseHit else sharpSparseMiss

theorem sharpSparseOneEvent_measure {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (S : Finset I) {j : I} (hj : j ∈ S) :
    sharpSparseProduct I ρ h₀ h₁ (sharpSparseOneEvent S j) =
      ENNReal.ofReal ρ * (ENNReal.ofReal (1-ρ))^(S.card-1) := by
  rw [sharpSparseProduct, sharpSparseOneEvent, Measure.pi_pi_finset]
  rw [← Finset.prod_erase_mul _ _ hj]
  have H : (∏ i ∈ S.erase j, (sharpSparsePMF ρ h₀ h₁).toMeasure
      (if i = j then sharpSparseHit else sharpSparseMiss)) =
      (ENNReal.ofReal (1-ρ))^(S.card-1) := by
    calc
      _ = ∏ _i ∈ S.erase j, ENNReal.ofReal (1-ρ) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi), sharpSparse_miss_measure]
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hj]
  rw [H, if_pos rfl, sharpSparse_hit_measure, mul_comm]

theorem sharpSparseOneEvent_disjoint {I : Type*} [DecidableEq I]
    (S : Finset I) : Set.PairwiseDisjoint (↑S) (sharpSparseOneEvent S) := by
  intro i hi j hj hij
  change Disjoint (sharpSparseOneEvent S i) (sharpSparseOneEvent S j)
  rw [Set.disjoint_left]
  intro ω hωi hωj
  have H1 := hωi i hi
  have H2 := hωj i hi
  simp only [if_neg hij] at H2
  simp [sharpSparseHit, sharpSparseMiss] at H1 H2
  rcases H1 with H | H <;> rw [H] at H2 <;> contradiction

theorem sharpSparseExactlyOne_measure {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (S : Finset I) :
    sharpSparseProduct I ρ h₀ h₁ (⋃ j ∈ S, sharpSparseOneEvent S j) =
      (S.card : ℝ≥0∞)*ENNReal.ofReal ρ*(ENNReal.ofReal (1-ρ))^(S.card-1) := by
  rw [measure_biUnion_finset (sharpSparseOneEvent_disjoint S)
    (fun _ _ => MeasurableSet.of_discrete)]
  calc
    _ = ∑ _j ∈ S, ENNReal.ofReal ρ * (ENNReal.ofReal (1-ρ))^(S.card-1) := by
      apply Finset.sum_congr rfl
      exact fun j hj => sharpSparseOneEvent_measure h₀ h₁ S hj
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

#print axioms sharpSparse_integral
#print axioms sharpSparse_moment
#print axioms sharpSparse_abs_le
#print axioms sharpSparseProduct_indep
#print axioms sharpSparseProduct_integral_eval
#print axioms sharpSparseExactlyOne_measure
end
end APSS
