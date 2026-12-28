module
public import APSS_MatrixHomogeneity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology
namespace APSS
set_option maxHeartbeats 1000000

/-- A finite-section estimate for every vector dominated in modulus by x
    implies absolute convergence of each coordinate series. -/
theorem section_row_absolute (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ∀ z : ℕ → ℝ, (∀ j < N, |z j| ≤ |x j|) →
      (∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, M i j * z j| ^ q) ≤ C ^ q)
    (i : ℕ) :
    Summable (fun j => |M i j * x j|) ∧ (∑' j, |M i j * x j|) ≤ C := by
  have hb : ∀ N : ℕ, (∑ j ∈ Finset.range N, |M i j * x j|) ≤ C := by
    intro N
    let K := max N (i+1)
    let z : ℕ → ℝ := fun j => if 0 ≤ M i j then |x j| else -|x j|
    have hz : ∀ j < K, |z j| ≤ |x j| := by
      intro j _
      dsimp [z]
      split <;> simp
    have eq : ∀ j, M i j * z j = |M i j * x j| := by
      intro j
      dsimp [z]
      rw [abs_mul]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    have heq : (∑ j ∈ Finset.range K, M i j * z j) =
        ∑ j ∈ Finset.range K, |M i j * x j| := Finset.sum_congr rfl (fun j _ => eq j)
    have hi : i ∈ Finset.range K := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
    have hh : |∑ j ∈ Finset.range K, M i j * z j| ^ q ≤ C ^ q :=
      (Finset.single_le_sum (f := fun a => |∑ j ∈ Finset.range K, M a j * z j| ^ q) (fun a _ => Real.rpow_nonneg (abs_nonneg _) _) hi).trans (h K z hz)
    have hs : (∑ j ∈ Finset.range K, |M i j * x j|) ≤ C := by
      rw [heq, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hh
      exact (Real.rpow_le_rpow_iff (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hC hq).mp hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (le_max_left N (i+1))) (fun _ _ _ => abs_nonneg _)).trans hs
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) hb,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hb⟩

/-- Finite-section power bounds imply the infinite output power bound and
    absolute convergence of every matrix-coordinate series (equation sections). -/
theorem section_output_power (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ∀ z : ℕ → ℝ, (∀ j < N, |z j| ≤ |x j|) →
      (∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, M i j * z j| ^ q) ≤ C ^ q) :
    (∀ i, Summable (fun j => |M i j * x j|)) ∧
    Summable (fun i => |∑' j, M i j * x j| ^ q) ∧
    (∑' i, |∑' j, M i j * x j| ^ q) ≤ C ^ q := by
  have ha : ∀ i, Summable (fun j => |M i j * x j|) :=
    fun i => (section_row_absolute M x hq hC h i).1
  have hs : ∀ i, Summable (fun j => M i j * x j) := by
    intro i
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using ha i
  have hb : ∀ k : ℕ, (∑ i ∈ Finset.range k, |∑' j, M i j * x j| ^ q) ≤ C ^ q := by
    intro k
    apply le_of_tendsto (tendsto_finsetSum (Finset.range k) (fun i _ =>
      (Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp (hs i).hasSum.tendsto_sum_nat.abs))
    filter_upwards [eventually_ge_atTop k] with N hN
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hN)
       (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans (h N x (fun _ _ => le_rfl))
  exact ⟨ha, summable_of_sum_range_le (fun i => Real.rpow_nonneg (abs_nonneg _) _) hb,
    Real.tsum_le_of_sum_range_le (fun i => Real.rpow_nonneg (abs_nonneg _) _) hb⟩

/-- The monotone convergence step in Theorems C and D, applied to the
    nonnegative moments of the finite section norms. -/
theorem section_moment_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (F n)) (hmono : Monotone F)
    {C : ℝ≥0∞} (hC : ∀ n, ∫⁻ ω, F n ω ∂μ ≤ C) :
    Measurable (fun ω => ⨆ n, F n ω) ∧
      (∫⁻ ω, (⨆ n, F n ω) ∂μ) ≤ C := by
  refine ⟨Measurable.iSup hm, ?_⟩
  rw [lintegral_iSup hm hmono]
  exact iSup_le hC

theorem section_moment_finite_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, Measurable (F n)) (hmono : Monotone F)
    {C : ℝ≥0∞} (hC : ∀ n, ∫⁻ ω, F n ω ∂μ ≤ C) (hfin : C < ⊤) :
    ∀ᵐ ω ∂μ, (⨆ n, F n ω) < ⊤ := by
  have h := section_moment_lintegral μ F hm hmono hC
  exact ae_lt_top h.1 (ne_of_lt (h.2.trans_lt hfin))

/-- The actual finite matrix operator norms bound all infinite coordinate
    sums and the output power series, for positive finite exponents. -/
theorem section_concrete_operator_bound (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    {p q S B : ℝ} (hp : 0 < p) (hq : 0 < q) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hmat : ∀ N : ℕ, matrixOperator p q (fun (i j : Fin N) => M i j) ≤ S)
    (hx : ∀ N : ℕ, (∑ j ∈ Finset.range N, |x j| ^ p) ≤ B) :
    (∀ i, Summable (fun j => |M i j * x j|)) ∧
    Summable (fun i => |∑' j, M i j * x j| ^ q) ∧
    (∑' i, |∑' j, M i j * x j| ^ q) ≤ S ^ q * B ^ (q/p) := by
  have hs : 0 ≤ S * B ^ (1/p) := mul_nonneg hS (Real.rpow_nonneg hB _)
  have he : (S * B ^ (1/p)) ^ q = S ^ q * B ^ (q/p) := by
    rw [Real.mul_rpow hS (Real.rpow_nonneg hB _), ← Real.rpow_mul hB]
    rw [show 1/p*q = q/p by ring]
  rw [← he]
  apply section_output_power M x hq hs
  intro N z hz
  rw [he]
  have H := matrixOperator_global hp hq (fun (i j : Fin N) => M i j) (fun j => z j)
  have H' : (∑ i ∈ Finset.range N, |∑ j ∈ Finset.range N, M i j * z j| ^ q) ≤
      (matrixOperator p q (fun (i j : Fin N) => M i j)) ^ q *
      (∑ j ∈ Finset.range N, |z j| ^ p) ^ (q/p) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => |∑ j ∈ Finset.range N, M i j * z j| ^ q),
      ← Fin.sum_univ_eq_sum_range (fun j => |z j| ^ p)]
    have hh : (∑ i : Fin N, |∑ j : Fin N, M i j * z j| ^ q) =
        ∑ i : Fin N, |∑ j ∈ Finset.range N, M i j * z j| ^ q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_eq_sum_range (fun j => M i j * z j)]
    rw [← hh]
    exact H
  refine H'.trans (mul_le_mul (Real.rpow_le_rpow (matrixOperator_nonneg hp hq _) (hmat N) hq.le) ?_ ?_ (Real.rpow_nonneg hS q))
  · apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _ (div_nonneg hq.le hp.le)
    exact (Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (abs_nonneg _) (hz j (Finset.mem_range.mp hj)) hp.le)).trans (hx N)
  · exact Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Coordinate-series convergence at the infinite output exponent. -/
theorem section_output_infinity (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ N : ℕ, ∀ z : ℕ → ℝ, (∀ j < N, |z j| ≤ |x j|) →
      ∀ i < N, |∑ j ∈ Finset.range N, M i j * z j| ≤ C) :
    (∀ i, Summable (fun j => |M i j * x j|)) ∧
    ∀ i, |∑' j, M i j * x j| ≤ C := by
  have hb : ∀ i N : ℕ, (∑ j ∈ Finset.range N, |M i j * x j|) ≤ C := by
    intro i N
    let K := max N (i+1)
    let z : ℕ → ℝ := fun j => if 0 ≤ M i j then |x j| else -|x j|
    have hz : ∀ j < K, |z j| ≤ |x j| := by
      intro j _
      dsimp [z]
      split <;> simp
    have hh := h K z hz i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
    have heq : (∑ j ∈ Finset.range K, M i j * z j) =
        ∑ j ∈ Finset.range K, |M i j * x j| := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [z]
      rw [abs_mul]
      split_ifs with hj
      · rw [abs_of_nonneg hj]
      · rw [abs_of_neg (lt_of_not_ge hj)]
        ring
    rw [heq, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (le_max_left N (i+1))) (fun _ _ _ => abs_nonneg _)).trans hh
  have ha : ∀ i, Summable (fun j => |M i j * x j|) :=
    fun i => summable_of_sum_range_le (fun _ => abs_nonneg _) (hb i)
  refine ⟨ha, ?_⟩
  intro i
  have hs : Summable (fun j => M i j * x j) := by
    apply Summable.of_norm
    simpa [Real.norm_eq_abs] using ha i
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.abs
  filter_upwards [eventually_ge_atTop (i+1)] with N hN
  exact h N x (fun _ _ => le_rfl) i (lt_of_lt_of_le (Nat.lt_succ_self i) hN)

#print axioms section_output_infinity
#print axioms section_concrete_operator_bound
#print axioms section_row_absolute
#print axioms section_output_power
#print axioms section_moment_lintegral
#print axioms section_moment_finite_ae
end APSS
