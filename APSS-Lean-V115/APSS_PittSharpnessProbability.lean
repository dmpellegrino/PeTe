import APSS_PittSharpnessEmbedding
import APSS_TheoremASharpnessAssembly
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

theorem pittFiniteRank_of_row_support {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
    (n : ℕ) (H : ∀ x i, n ≤ i → T x i = 0) :
    FiniteDimensional ℝ T.toLinearMap.range := by
  let L : T.toLinearMap.range →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j => x.val j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective L
  intro x y h
  apply Subtype.ext
  apply lp.ext
  funext i
  by_cases hi : i<n
  · exact congrFun h ⟨i,hi⟩
  · obtain ⟨a,ha⟩ := x.property
    obtain ⟨b,hb⟩ := y.property
    change T a = x.val at ha
    change T b = y.val at hb
    rw [← ha,← hb,H a i (Nat.le_of_not_gt hi),H b i (Nat.le_of_not_gt hi)]

/-- Countably many independent copies of the sparse three-point law. -/
def pittInfiniteSparse (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    Measure ((ℕ × ℕ) → Fin 3) :=
  Measure.infinitePi fun _ => (sharpSparsePMF ρ h₀ h₁).toMeasure

instance pittInfiniteSparse_probability (ρ : ℝ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    IsProbabilityMeasure (pittInfiniteSparse ρ h₀ h₁) := by
  unfold pittInfiniteSparse
  infer_instance

def pittSparseRestriction (n : ℕ) (ω : (ℕ × ℕ) → Fin 3) :
    (Fin n × Fin n) → Fin 3 := fun ij => ω (ij.1,ij.2)

theorem pittSparseRestriction_measurable (n : ℕ) : Measurable (pittSparseRestriction n) := by
  unfold pittSparseRestriction
  exact measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem pittInfiniteSparse_map (n : ℕ) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (pittInfiniteSparse ρ h₀ h₁).map (pittSparseRestriction n) =
      sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁ := by
  unfold pittInfiniteSparse pittSparseRestriction sharpSparseProduct
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun ij : Fin n × Fin n =>
    ((ij.1 : ℕ),(ij.2 : ℕ))) (fun a b H => Prod.ext (Fin.ext (congrArg Prod.fst H))
      (Fin.ext (congrArg Prod.snd H))),Measure.infinitePi_eq_pi]

theorem pittInfiniteSparse_marginal {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (i : ℕ × ℕ) (f : Fin 3 → ℝ) :
    (∫ ω, f (ω i) ∂pittInfiniteSparse ρ h₀ h₁) =
      ∫ x, f x ∂(sharpSparsePMF ρ h₀ h₁).toMeasure := by
  unfold pittInfiniteSparse
  let μ : ℕ × ℕ → Measure (Fin 3) := fun _ => (sharpSparsePMF ρ h₀ h₁).toMeasure
  change (∫ ω, f (ω i) ∂Measure.infinitePi μ) = ∫ x, f x ∂μ i
  rw [← (measurePreserving_eval_infinitePi μ i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (Measurable.of_discrete : Measurable f).aestronglyMeasurable]

def PittSharpUniform (p q u C : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
      (Z : ℕ → ℕ → Ω → ℝ),
    FiniteDimensional ℝ T.toLinearMap.range →
    (∃ b : ℝ, 0 ≤ b ∧ ∀ i j ω, |Z i j ω| ≤ b) →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^u) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^u ∂μ) = 1) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    (∫⁻ ω, infiniteSectionNorm (fun i j => T (lp.single (ENNReal.ofReal p) j 1) i * Z i j ω) p q ∂μ)
      ≤ ENNReal.ofReal (C*‖T‖)

/-- A putative uniform bound in D, even restricted to finite-rank input
and uniformly bounded independent centered multipliers, gives a finite
test estimate with the same constant and the sparse law. -/
theorem pittSharpFiniteSparse_estimate {p q u C : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hu : 0 < u) (hC : 0 ≤ C)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (H : PittSharpUniform p q u C) {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    (∫ ω, matrixOperator p q (fun i j => A i j*sharpSparseValue (sharpAmplitude n u) (ω (i,j)))
      ∂sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn))
      ≤ C*matrixOperator p q A := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨T,hT,HT,HTsupp⟩ := pittFinitePad_exists_clm hp hq A
  let μ := pittInfiniteSparse (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn)
  let ν := sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn)
  let Z : ℕ → ℕ → ((ℕ × ℕ) → Fin 3) → ℝ := fun i j ω =>
    sharpSparseValue (sharpAmplitude n u) (ω (i,j))
  have hm (i j : ℕ) : Measurable (Z i j) := (Measurable.of_discrete : Measurable (sharpSparseValue _)).comp (measurable_pi_apply _)
  have hind : iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ := by
    exact iIndepFun_infinitePi fun _ => Measurable.of_discrete
  have hi (i j : ℕ) : Integrable (fun ω => |Z i j ω|^u) μ := by
    apply Integrable.of_bound ((continuous_abs.measurable.comp (hm i j)).pow measurable_const).aestronglyMeasurable (|sharpAmplitude n u|^u)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (sharpSparse_abs_le _ _) hu.le
  have hZ (i j : ℕ) : (∫ ω, |Z i j ω|^u ∂μ) = 1 := by
    dsimp [Z,μ]
    rw [pittInfiniteSparse_marginal _ _ (i,j) (fun x => |sharpSparseValue (sharpAmplitude n u) x|^u)]
    exact sharp_sparse_normalized_integral hn hu
  have hc (i j : ℕ) : (∫ ω, Z i j ω ∂μ) = 0 := by
    dsimp [Z,μ]
    rw [pittInfiniteSparse_marginal _ _ (i,j) (sharpSparseValue (sharpAmplitude n u)),sharpSparse_integral]
  have HD := H _ μ T Z (pittFiniteRank_of_row_support T n HTsupp)
    ⟨|sharpAmplitude n u|,abs_nonneg _,fun i j ω => sharpSparse_abs_le _ _⟩ hm hind hi hZ hc
  let f : ((Fin n × Fin n) → Fin 3) → ℝ := fun ω =>
    matrixOperator p q (fun i j => A i j*sharpSparseValue (sharpAmplitude n u) (ω (i,j)))
  have hf0 (ω) : 0 ≤ f ω := matrixOperator_nonneg hp0 hq0 _
  have hpoint (ω : (ℕ × ℕ) → Fin 3) :
      ENNReal.ofReal (f (pittSparseRestriction n ω)) ≤ infiniteSectionNorm
        (fun i j => T (lp.single (ENNReal.ofReal p) j 1) i * Z i j ω) p q := by
    unfold infiniteSectionNorm
    have K := le_iSup (fun k : ℕ => ENNReal.ofReal (matrixOperator p q
      (fun (i j : Fin k) => T (lp.single (ENNReal.ofReal p) j 1) i * Z i j ω))) n
    simpa only [HT,pittFinitePad_fin,f,pittSparseRestriction,Z] using K
  have hfI : Integrable f ν := sharp_integrable_finite _ _
  have Hlin : ENNReal.ofReal (∫ ω, f ω ∂ν) ≤ ENNReal.ofReal (C*matrixOperator p q A) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfI (ae_of_all _ hf0)]
    change (∫⁻ ω, ENNReal.ofReal (f ω) ∂sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn)) ≤ _
    rw [← pittInfiniteSparse_map n (sharpρ_nonneg n) (sharpρ_le_one hn),
      lintegral_map (Measurable.of_discrete : Measurable f).ennreal_ofReal (pittSparseRestriction_measurable n)]
    exact (lintegral_mono hpoint).trans (HD.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT hC)))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (matrixOperator_nonneg hp0 hq0 A))).mp Hlin

#print axioms pittFiniteRank_of_row_support
#print axioms pittInfiniteSparse_map
#print axioms pittSharpFiniteSparse_estimate
end
end APSS
