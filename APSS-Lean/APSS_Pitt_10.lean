import Mathlib.Analysis.Complex.ExponentialBounds
import SLT.GaussianLipConcen
import FoML.Entropy.MaximalInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace APSS

/- Initial deterministic primitives for the square-function quantities
   in equations (sq1), (sq2) and the finite-section formulation.
   These are not the two conjectures. -/

def varianceMatrix {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    Fin m → Fin n → ℝ :=
  fun i j => A i j ^ 2

theorem varianceMatrix_nonneg {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    0 ≤ varianceMatrix A i j := by
  exact sq_nonneg (A i j)

theorem square_function_identity {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    (∑ j, (A i j * x j)^2) = ∑ j, varianceMatrix A i j * (x j)^2 := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [varianceMatrix]
  ring

theorem square_function_nonneg {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    0 ≤ ∑ j, varianceMatrix A i j * (x j)^2 := by
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (varianceMatrix_nonneg A i j) (sq_nonneg (x j))

theorem variance_transpose {m n : ℕ}
    (A : Fin m → Fin n → ℝ) :
    varianceMatrix (fun j i => A i j) = fun j i => varianceMatrix A i j := by
  rfl

/- The scalar diagonal-factorization exponent identities, equation (h)
   and the end of Lemma factor. -/
theorem factor_exponents (q r : ℝ) (hq : 0 < q) (hqr : q < r) :
    let h := q * r / (r - q)
    0 < h ∧ 1 / q = 1 / r + 1 / h ∧
      (1 - q / r) * (h / r) = q / r ∧ q * h / r + q = h := by
  have hr : 0 < r := lt_trans hq hqr
  have hd : 0 < r - q := sub_pos.mpr hqr
  dsimp
  refine ⟨div_pos (mul_pos hq hr) hd, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hq, ne_of_gt hr, ne_of_gt hd]; ring
  · field_simp [ne_of_gt hr, ne_of_gt hd]
  · field_simp [ne_of_gt hr, ne_of_gt hd]; ring

/- Abstract finite-section criterion: uniform two-sided comparison transfers
   boundedness. The actual random operator norms and Gaussian integrability
   are separate proof obligations. -/
theorem uniform_section_comparison (u v : ℕ → ℝ) (c C : ℝ)
    (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ n, c * v n ≤ u n) (hu : ∀ n, u n ≤ C * v n) :
    (∃ M : ℝ, ∀ n, u n ≤ M) ↔ (∃ M : ℝ, ∀ n, v n ≤ M) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / c, fun n => ?_⟩
    apply (le_div_iff₀ hc).2
    calc
      v n * c = c * v n := mul_comm _ _
      _ ≤ u n := hl n
      _ ≤ M := hM n
  · rintro ⟨M, hM⟩
    exact ⟨C * M, fun n => (hu n).trans (mul_le_mul_of_nonneg_left (hM n) hC.le)⟩

#print axioms varianceMatrix_nonneg
#print axioms square_function_identity
#print axioms square_function_nonneg
#print axioms variance_transpose
#print axioms factor_exponents
#print axioms uniform_section_comparison


/-- A bound on the power sum, also valid for exponents below one. -/
def lpBound {n : ℕ} (p R : ℝ) (x : Fin n → ℝ) : Prop :=
  ∑ j, |x j| ^ p ≤ R ^ p

theorem square_unit {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpBound (p/2) 1 (fun j => x j ^ 2) ↔ lpBound p 1 x := by
  have h (j : Fin n) : |x j ^ 2| ^ (p/2) = |x j| ^ p := by
    rw [abs_pow, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (2 : ℝ) * (p/2) = p by ring]
  simp only [lpBound, h, Real.one_rpow]

theorem square_section_bound_iff {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q R : ℝ) (hq : 0 < q) :
    (∀ z : Fin n → ℝ, lpBound (p/2) 1 z →
      lpBound (q/2) (R^2) (fun i => ∑ j, varianceMatrix A i j * z j)) ↔
    (∀ x : Fin n → ℝ, lpBound p 1 x →
      lpBound (q/2) (R^2) (fun i => ∑ j, (A i j * x j)^2)) := by
  constructor
  · intro h x hx
    simp only [square_function_identity]
    exact h _ ((square_unit p x).mpr hx)
  · intro h z hz
    let x := fun j => Real.sqrt |z j|
    have hx (j : Fin n) : x j ^ 2 = |z j| := Real.sq_sqrt (abs_nonneg _)
    have hu : lpBound p 1 x := by
      apply (square_unit p x).mp
      simpa only [lpBound, hx, abs_abs] using hz
    have hb := h x hu
    simp only [square_function_identity, hx] at hb
    unfold lpBound at hb ⊢
    refine le_trans (Finset.sum_le_sum ?_) hb
    intro i _
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (le_abs_self _))
    exact le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [abs_mul, abs_of_nonneg (varianceMatrix_nonneg A i j)])

#print axioms square_unit
#print axioms square_section_bound_iff
noncomputable def rowSquare {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : ℝ := Real.sqrt (∑ j, (A i j * x j)^2)

theorem rowSquare_sq {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin m) : rowSquare A x i ^ 2 = ∑ j, (A i j * x j)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rowSquare_bound {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    (q R : ℝ) (hR : 0 ≤ R) :
    lpBound q R (rowSquare A x) ↔
      lpBound (q/2) (R^2) (fun i => ∑ j, (A i j * x j)^2) := by
  have hs (a : ℝ) (ha : 0 ≤ a) : (a^2 : ℝ) ^ (q/2) = a ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha, show (2 : ℝ) * (q/2) = q by ring]
  have he (i : Fin m) : |∑ j, (A i j * x j)^2| ^ (q/2) = |rowSquare A x i| ^ q := by
    rw [← rowSquare_sq, abs_pow, hs _ (abs_nonneg _)]
  simp only [lpBound, he, hs R hR]

theorem finite_row_iff {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q R : ℝ) (hq : 0 < q) (hR : 0 ≤ R) :
    (∀ z : Fin n → ℝ, lpBound (p/2) 1 z →
      lpBound (q/2) (R^2) (fun i => ∑ j, varianceMatrix A i j * z j)) ↔
    (∀ x : Fin n → ℝ, lpBound p 1 x → lpBound q R (rowSquare A x)) := by
  simp only [square_section_bound_iff A p q R hq, rowSquare_bound A _ q R hR]

theorem infinity_row_iff {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (q R : ℝ) (hq : 0 < q) :
    (∀ x : Fin n → ℝ, (∀ j, |x j| ≤ 1) → lpBound q R (rowSquare A x)) ↔
    (∑ i, (Real.sqrt (∑ j, A i j ^ 2)) ^ q) ≤ R ^ q := by
  constructor
  · intro h
    simpa [lpBound, rowSquare, abs_of_nonneg (Real.sqrt_nonneg _)] using
      h (fun _ => 1) (by simp)
  · intro h x hx
    unfold lpBound
    refine le_trans (Finset.sum_le_sum ?_) h
    intro i _
    unfold rowSquare
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ hq.le
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j _
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hx j) 2)

#print axioms rowSquare_sq
#print axioms rowSquare_bound
#print axioms finite_row_iff
#print axioms infinity_row_iff
open MeasureTheory

/-- The second moment only uses orthonormality in L². -/
theorem second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (g : Fin n → Ω → ℝ)
    (hi : ∀ j k, Integrable (fun ω => g j ω * g k ω) μ)
    (ho : ∀ j k, (∫ ω, g j ω * g k ω ∂μ) = if j = k then 1 else 0)
    (b : Fin n → ℝ) :
    (∫ ω, (∑ j, b j * g j ω)^2 ∂μ) = ∑ j, b j ^ 2 := by
  let f := fun j k ω => (b j * b k) * (g j ω * g k ω)
  have hf (j k) : Integrable (f j k) μ := (hi j k).const_mul _
  have he (ω : Ω) : (∑ j, b j * g j ω)^2 = ∑ j, ∑ k, f j k ω := by
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hf j k))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hf j k)]
  simp [f, integral_const_mul, ho, sq]

#print axioms second_moment
open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}

theorem weighted_gaussian {g : Ω → ℝ} (hg : μ.map g = gaussianReal 0 1) (b : ℝ) :
    HasSubgaussianMGF (fun ω => b * g ω) ⟨b^2, sq_nonneg _⟩ μ := by
  have he (t : ℝ) : mgf (fun ω => b * g ω) μ t = Real.exp (b^2 * t^2 / 2) := by
    have e : mgf (fun ω => b * g ω) μ t = mgf g μ (t*b) := by
      unfold mgf
      simp only [mul_assoc]
    rw [e, mgf_gaussianReal hg]
    congr 1
    simp only [NNReal.coe_one]
    ring
  constructor
  · intro t
    by_contra hn
    have hz := he t
    unfold mgf at hz
    rw [integral_undef hn] at hz
    exact (Real.exp_pos _).ne hz
  · intro t
    exact (he t).le

theorem gaussian_sum_tail {ι : Type*} [Fintype ι] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ j, b j * g j ω} ≤ Real.exp (-t^2 / (2 * ∑ j, b j ^ 2)) := by
  have h : iIndepFun (fun j ω => b j * g j ω) μ :=
    hi.comp (fun j x => b j * x) (fun j => measurable_const.mul measurable_id)
  let c : ι → ℝ≥0 := fun j => ⟨b j ^ 2, sq_nonneg _⟩
  have he : ((∑ j, c j : ℝ≥0) : ℝ) = ∑ j, b j ^ 2 := by
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (c := c) (s := Finset.univ) h
    (fun j _ => weighted_gaussian (hg j) (b j)) ht
  rw [he] at hb
  exact hb

#print axioms weighted_gaussian
#print axioms gaussian_sum_tail

theorem gaussian_abs_tail {ι : Type*} [Fintype ι] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ j, b j * g j ω|} ≤
      2 * Real.exp (-t^2 / (2 * ∑ j, b j ^ 2)) := by
  have he : {ω | t ≤ |∑ j, b j * g j ω|} =
      {ω | t ≤ ∑ j, b j * g j ω} ∪ {ω | t ≤ ∑ j, -(b j) * g j ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, neg_mul, Finset.sum_neg_distrib,
      abs_eq_max_neg, le_max_iff]
  rw [he, two_mul]
  refine (measureReal_union_le _ _).trans (add_le_add (gaussian_sum_tail hi hg b ht) ?_)
  simpa only [neg_sq] using gaussian_sum_tail hi hg (fun j => -(b j)) ht

/-- For fixed x. Different rows need not be independent. -/
theorem gaussian_rows_tail (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    {g : Fin m → Fin n → Ω → ℝ} (hi : ∀ i, iIndepFun (g i) μ)
    (hg : ∀ i j, μ.map (g i j) = gaussianReal 0 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ i, t ≤ |∑ j, A i j * x j * g i j ω|} ≤
      ∑ i, 2 * Real.exp (-t^2 / (2 * rowSquare A x i ^ 2)) := by
  rw [Set.setOf_exists]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [rowSquare_sq]
  exact gaussian_abs_tail (hi i) (hg i) (fun j => A i j * x j) ht

#print axioms gaussian_abs_tail
#print axioms gaussian_rows_tail
variable {ι κ : Type*} [Fintype ι]

theorem finite_tests_tail [Fintype κ] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : κ → ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ k, t ≤ |∑ j, b k j * g j ω|} ≤
      ∑ k, 2 * Real.exp (-t^2 / (2 * ∑ j, b k j ^ 2)) := by
  rw [Set.setOf_exists]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun k _ => gaussian_abs_tail hi hg (b k) ht)

noncomputable def testSup (b : κ → ι → ℝ) (u : ι → ℝ) : ℝ :=
  ⨆ k, |∑ j, b k j * u j|

theorem test_bound (b : κ → ι → ℝ) {L : ℝ}
    (hb : ∀ k, Real.sqrt (∑ j, b k j ^ 2) ≤ L) (u : ι → ℝ) (k : κ) :
    |∑ j, b k j * u j| ≤ L * Real.sqrt (∑ j, u j ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |b k j|) (fun j => |u j|)
  simp only [sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hb k) (Real.sqrt_nonneg _))

theorem testSup_sub [Nonempty κ] (b : κ → ι → ℝ) {L : ℝ}
    (hb : ∀ k, Real.sqrt (∑ j, b k j ^ 2) ≤ L) (u v : ι → ℝ) :
    testSup b u - testSup b v ≤ L * Real.sqrt (∑ j, (u j - v j)^2) := by
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro k
  have hv : |∑ j, b k j * v j| ≤ testSup b v :=
    le_ciSup (f := fun k => |∑ j, b k j * v j|) ⟨_, Set.forall_mem_range.mpr
      (test_bound b hb v)⟩ k
  have hd := test_bound b hb (fun j => u j - v j) k
  simp only [mul_sub, Finset.sum_sub_distrib] at hd
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hd)).trans
    (add_le_add le_rfl hv)

theorem testSup_lipschitz [Nonempty κ] (b : κ → ι → ℝ) {L : ℝ}
    (hb : ∀ k, Real.sqrt (∑ j, b k j ^ 2) ≤ L) (u v : ι → ℝ) :
    |testSup b u - testSup b v| ≤ L * Real.sqrt (∑ j, (u j - v j)^2) := by
  rw [abs_sub_le_iff]
  refine ⟨testSup_sub b hb u v, ?_⟩
  simpa only [show ∀ j, (v j - u j)^2 = (u j - v j)^2 from fun j => sub_sq_comm _ _]
    using testSup_sub b hb v u

#print axioms finite_tests_tail
#print axioms test_bound
#print axioms testSup_sub
#print axioms testSup_lipschitz

/-- The family may be infinite, e.g. pairs from two unit balls. -/
def matrixTest (A : Fin m → Fin n → ℝ) (x : κ → Fin n → ℝ)
    (y : κ → Fin m → ℝ) (k : κ) (ij : Fin m × Fin n) : ℝ :=
  y k ij.1 * (A ij.1 ij.2 * x k ij.2)

theorem matrixTest_energy (A : Fin m → Fin n → ℝ) (x : κ → Fin n → ℝ)
    (y : κ → Fin m → ℝ) (k : κ) :
    (∑ ij, matrixTest A x y k ij ^ 2) =
      ∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [matrixTest, rowSquare_sq, Finset.mul_sum, mul_pow]

theorem matrix_lipschitz [Nonempty κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {L : ℝ}
    (h : ∀ k, Real.sqrt (∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2) ≤ L)
    (u v : Fin m × Fin n → ℝ) :
    |testSup (matrixTest A x y) u - testSup (matrixTest A x y) v| ≤
      L * Real.sqrt (∑ ij, (u ij - v ij)^2) := by
  apply testSup_lipschitz
  intro k
  rw [matrixTest_energy]
  exact h k

theorem matrix_tests_tail [Fintype κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {g : Fin m × Fin n → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ ij, μ.map (g ij) = gaussianReal 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ k, t ≤ |∑ i, ∑ j, y k i * (A i j * x k j) * g (i,j) ω|} ≤
      ∑ k, 2 * Real.exp (-t^2 / (2 * ∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2)) := by
  have h := finite_tests_tail hi hg (matrixTest A x y) ht
  simp only [matrixTest_energy] at h
  simpa only [Fintype.sum_prod_type, matrixTest] using h

#print axioms matrixTest_energy
#print axioms matrix_lipschitz
#print axioms matrix_tests_tail

theorem testSup_euclidean [Nonempty κ] (b : κ → ι → ℝ) {L : ℝ≥0}
    (hb : ∀ k, Real.sqrt (∑ j, b k j ^ 2) ≤ (L : ℝ)) :
    LipschitzWith L (fun u : EuclideanSpace ℝ ι => testSup b (fun j => u j)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using
    testSup_lipschitz b hb (fun j => u j) (fun j => v j)

theorem matrix_euclidean [Nonempty κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {L : ℝ≥0}
    (h : ∀ k, Real.sqrt (∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2) ≤ (L : ℝ)) :
    LipschitzWith L (fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have he := matrix_lipschitz A x y h (fun ij => u (finProdFinEquiv ij))
    (fun ij => v (finProdFinEquiv ij))
  rw [Equiv.sum_comp finProdFinEquiv (fun j => (u j - v j)^2)] at he
  simpa only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs] using he

#print axioms testSup_euclidean
#print axioms matrix_euclidean

theorem lpBound_root {q R : ℝ} {v : Fin m → ℝ} (hq : 0 < q) (hR : 0 ≤ R)
    (hv : lpBound q R v) : (∑ i, |v i| ^ q) ^ (1/q) ≤ R := by
  refine (Real.rpow_le_rpow (by positivity) hv (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [← Real.rpow_mul hR, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem dual_energy {q r R : ℝ} (hqr : q.HolderConjugate r) (hR : 0 ≤ R)
    {v y : Fin m → ℝ} (hv : lpBound q R v) (hy : lpBound r 1 y) :
    Real.sqrt (∑ i, y i ^ 2 * v i ^ 2) ≤ R := by
  have hs : (∑ i, y i ^ 2 * v i ^ 2) ≤ (∑ i, |v i| * |y i|)^2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i => |v i| * |y i|) (fun _ _ => by positivity)
    simpa only [mul_pow, sq_abs, mul_comm] using h
  refine (Real.sqrt_le_sqrt hs).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  refine (Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |v i|) (fun i => |y i|) hqr).trans ?_
  simp only [abs_abs]
  exact (mul_le_mul (lpBound_root hqr.pos hR hv)
    (lpBound_root hqr.symm.pos zero_le_one hy) (by positivity) hR).trans_eq (mul_one _)

theorem matrix_lipschitz_of_variance [Nonempty κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {L : ℝ≥0}
    {p q r : ℝ} (hqr : q.HolderConjugate r)
    (hx : ∀ k, lpBound p 1 (x k)) (hy : ∀ k, lpBound r 1 (y k))
    (hA : ∀ z : Fin n → ℝ, lpBound (p/2) 1 z →
      lpBound (q/2) ((L : ℝ)^2) (fun i => ∑ j, varianceMatrix A i j * z j)) :
    LipschitzWith L (fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))) := by
  apply matrix_euclidean
  intro k
  exact dual_energy hqr L.property
    ((finite_row_iff A p q L hqr.pos L.property).mp hA _ (hx k)) (hy k)

#print axioms lpBound_root
#print axioms dual_energy
#print axioms matrix_lipschitz_of_variance

theorem matrix_lipschitz_infty [Nonempty κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {L : ℝ≥0}
    {q r : ℝ} (hqr : q.HolderConjugate r)
    (hx : ∀ k j, |x k j| ≤ 1) (hy : ∀ k, lpBound r 1 (y k))
    (hA : (∑ i, (Real.sqrt (∑ j, A i j ^ 2)) ^ q) ≤ (L : ℝ)^q) :
    LipschitzWith L (fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))) := by
  apply matrix_euclidean
  intro k
  exact dual_energy hqr L.property
    ((infinity_row_iff A q L hqr.pos).mpr hA _ (hx k)) (hy k)

theorem matrix_lipschitz_one [Nonempty κ] (A : Fin m → Fin n → ℝ)
    (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ) {L : ℝ≥0}
    (hy : ∀ k i, |y k i| ≤ 1) (hA : ∀ k, lpBound 1 L (rowSquare A (x k))) :
    LipschitzWith L (fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))) := by
  apply matrix_euclidean
  intro k
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => |y k i| * |rowSquare A (x k) i|) (fun _ _ => by positivity)
  simp only [mul_pow, sq_abs] at hs
  refine (Real.sqrt_le_sqrt hs).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  have h := hA k
  simp only [lpBound, Real.rpow_one] at h
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (abs_nonneg _) (hy k i)).trans h

#print axioms matrix_lipschitz_infty
#print axioms matrix_lipschitz_one
end APSS

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace APSS

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Finite sums of independent centered Gaussians have Gaussian law,
with variance equal to the sum of their variances. -/
theorem gaussian_finite_sum_map {X : ι → Ω → ℝ} (v : ι → ℝ≥0)
    (hi : iIndepFun X μ) (hg : ∀ i, μ.map (X i) = gaussianReal 0 (v i))
    (s : Finset ι) :
    μ.map (∑ i ∈ s, X i) = gaussianReal 0 (∑ i ∈ s, v i) := by
  classical
  haveI : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  have hm (i : ι) : AEMeasurable (X i) μ :=
    AEMeasurable.of_map_ne_zero (by rw [hg i]; exact IsProbabilityMeasure.ne_zero _)
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      change μ.map (fun _ : Ω => (0 : ℝ)) = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
  | insert i s hi_s hs =>
      rw [Finset.sum_insert hi_s, Finset.sum_insert hi_s]
      have h := gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_finsetSum_of_notMem₀ hm hi_s).symm (hg i) hs
      simpa only [zero_add] using h

theorem gaussian_weighted_sum_map [Fintype ι] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : ι → ℝ) :
    μ.map (fun ω => ∑ j, b j * g j ω) =
      gaussianReal 0 (∑ j, (⟨b j ^ 2, sq_nonneg _⟩ : ℝ≥0)) := by
  have h : iIndepFun (fun j ω => b j * g j ω) μ :=
    hi.comp (fun j x => b j * x) (fun j => measurable_const.mul measurable_id)
  have he (j : ι) : μ.map (fun ω => b j * g j ω) =
      gaussianReal 0 (⟨b j ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
    have hl : HasLaw (g j) (gaussianReal 0 1) μ :=
      ⟨AEMeasurable.of_map_ne_zero (by rw [hg j]; exact IsProbabilityMeasure.ne_zero _), hg j⟩
    simpa only [mul_zero, mul_one, NNReal.mk] using (gaussianReal_const_mul hl (b j)).map_eq
  have hsum := gaussian_finite_sum_map (fun j => ⟨b j ^ 2, sq_nonneg _⟩) h he Finset.univ
  have heq : (∑ j, fun ω => b j * g j ω) = (fun ω => ∑ j, b j * g j ω) := by
    funext ω
    rw [Finset.sum_apply]
  rw [heq] at hsum
  exact hsum

theorem gaussian_weighted_power_integrable [Fintype ι] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : ι → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω => |∑ j, b j * g j ω| ^ p) μ := by
  have h : iIndepFun (fun j ω => b j * g j ω) μ :=
    hi.comp (fun j x => b j * x) (fun j => measurable_const.mul measurable_id)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun
    (c := fun j => ⟨b j ^ 2, sq_nonneg _⟩) (s := Finset.univ) h
    (fun j _ => weighted_gaussian (hg j) (b j))
  exact integrable_rpow_abs_of_integrable_exp_mul one_ne_zero
    (hs.integrable_exp_mul 1) (hs.integrable_exp_mul (-1)) hp

#print axioms gaussian_finite_sum_map
#print axioms gaussian_weighted_sum_map
#print axioms gaussian_weighted_power_integrable

/-- Scaling all absolute moments reduces to a one-dimensional standard Gaussian. -/
theorem gaussian_weighted_power_integral [Fintype ι] {g : ι → Ω → ℝ}
    (hi : iIndepFun g μ) (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (b : ι → ℝ) (p : ℝ) (hp : 0 ≤ p) :
    (∫ ω, |∑ j, b j * g j ω| ^ p ∂μ) =
      (Real.sqrt (∑ j, b j ^ 2)) ^ p *
        (∫ t, |t| ^ p ∂gaussianReal 0 1) := by
  let v : ℝ≥0 := ∑ j, ⟨b j ^ 2, sq_nonneg _⟩
  let r := Real.sqrt (v : ℝ)
  have hv : (v : ℝ) = ∑ j, b j ^ 2 := by
    dsimp [v]
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : NNReal.mk (r^2) (sq_nonneg _) = v := by
    apply NNReal.eq
    change r ^ 2 = (v : ℝ)
    exact Real.sq_sqrt v.property
  have hmap : (gaussianReal 0 1).map (fun t => r*t) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one, hr2]
  have hl : μ.map (fun ω => ∑ j, b j * g j ω) = gaussianReal 0 v :=
    gaussian_weighted_sum_map hi hg b
  have hm : AEMeasurable (fun ω => ∑ j, b j * g j ω) μ :=
    AEMeasurable.of_map_ne_zero (by rw [hl]; exact IsProbabilityMeasure.ne_zero _)
  calc
    (∫ ω, |∑ j, b j * g j ω| ^ p ∂μ) =
        ∫ t, |t| ^ p ∂gaussianReal 0 v := by
      rw [← hl, integral_map hm (by fun_prop)]
    _ = ∫ t, |r*t| ^ p ∂gaussianReal 0 1 := by
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
    _ = r ^ p * (∫ t, |t| ^ p ∂gaussianReal 0 1) := by
      simp only [abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg _), integral_const_mul]
    _ = _ := by rw [← hv]

#print axioms gaussian_weighted_power_integral

/-- The moment of each row is its square function to the given power
times the corresponding standard Gaussian moment. -/
theorem gaussian_row_power_integral {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin m)
    {g : Fin m → Fin n → Ω → ℝ}
    (hi : iIndepFun (g i) μ) (hg : ∀ j, μ.map (g i j) = gaussianReal 0 1)
    (p : ℝ) (hp : 0 ≤ p) :
    (∫ ω, |∑ j, A i j * x j * g i j ω| ^ p ∂μ) =
      (rowSquare A x i)^p * (∫ t, |t|^p ∂gaussianReal 0 1) := by
  exact gaussian_weighted_power_integral hi hg (fun j => A i j * x j) p hp

#print axioms gaussian_row_power_integral
end APSS

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace APSS

/-- Uniform sub-Gaussian maximal inequality via FoML. This is the equal-scale
case needed in the discretization argument; unequal scales require a separate
weighted estimate. -/
theorem uniform_subgaussian_maximum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (hcard : 1 < S.card)
    (X : ι → Ω → ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ i ∈ S, HasSubgaussianMGF (X i) (r^2) μ) :
    (∫ ω, S.sup' hS (fun i => X i ω) ∂μ) ≤
      (r : ℝ) * Real.sqrt (2 * Real.log S.card) := by
  apply ProbabilityTheory.maximal_inequality_finset μ S.card S rfl X (r : ℝ)
    hcard (by exact_mod_cast hr) hS
  · intro i hi t
    rw [← ofReal_integral_eq_lintegral_ofReal ((hX i hi).integrable_exp_mul t)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mgf, NNReal.coe_pow, mul_comm (t^2) ((r : ℝ)^2)]
      using (hX i hi).mgf_le t
  · intro i hi
    exact (hX i hi).aemeasurable

#print axioms uniform_subgaussian_maximum
end APSS

namespace APSS
variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem expected_row_power_sum {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    {g : Fin m → Fin n → Ω → ℝ} (hi : ∀ i, iIndepFun (g i) μ)
    (hg : ∀ i j, μ.map (g i j) = gaussianReal 0 1) (p : ℝ) (hp : 0 ≤ p) :
    (∫ ω, ∑ i, |∑ j, A i j * x j * g i j ω| ^ p ∂μ) =
      (∑ i, (rowSquare A x i)^p) * (∫ t, |t|^p ∂gaussianReal 0 1) := by
  rw [integral_finsetSum _ (fun i _ =>
    gaussian_weighted_power_integrable (hi i) (hg i) (fun j => A i j * x j) hp)]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => gaussian_row_power_integral A x i (hi i) (hg i) p hp

theorem subgaussian_parameter_mono {X : Ω → ℝ} {c d : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hcd : c ≤ d) : HasSubgaussianMGF X d μ :=
  ⟨hX.integrable_exp_mul, fun t => (hX.mgf_le t).trans
    (Real.exp_le_exp.mpr (by gcongr))⟩

theorem gaussian_linear_family_maximum [Fintype ι] [DecidableEq κ]
    {g : ι → Ω → ℝ} (hi : iIndepFun g μ)
    (hg : ∀ j, μ.map (g j) = gaussianReal 0 1)
    (S : Finset κ) (hS : S.Nonempty) (hcard : 1 < S.card)
    (b : κ → ι → ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hb : ∀ k ∈ S, ∑ j, b k j ^ 2 ≤ (r : ℝ)^2) :
    (∫ ω, S.sup' hS (fun k => ∑ j, b k j * g j ω) ∂μ) ≤
      (r : ℝ) * Real.sqrt (2 * Real.log S.card) := by
  haveI : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  apply uniform_subgaussian_maximum μ S hS hcard _ hr
  intro k hk
  have h : iIndepFun (fun j ω => b k j * g j ω) μ :=
    hi.comp (fun j t => b k j * t) (fun j => measurable_const.mul measurable_id)
  let c : ι → ℝ≥0 := fun j => ⟨b k j ^ 2, sq_nonneg _⟩
  have hsg := HasSubgaussianMGF.sum_of_iIndepFun
    (c := c) (s := Finset.univ) h
    (fun j _ => weighted_gaussian (hg j) (b k j))
  apply subgaussian_parameter_mono hsg
  have he : ((∑ j, c j : ℝ≥0) : ℝ) = ∑ j, b k j ^ 2 := by
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  apply NNReal.coe_le_coe.mp
  rw [he, NNReal.coe_pow]
  exact hb k hk

#print axioms expected_row_power_sum
#print axioms subgaussian_parameter_mono
#print axioms gaussian_linear_family_maximum
end APSS

open MeasureTheory
open scoped BigOperators NNReal

namespace APSS

theorem matrix_centered_gaussian_tail {m n : ℕ} {κ : Type*} [Nonempty κ]
    (A : Fin m → Fin n → ℝ) (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ)
    {L : ℝ≥0} (hd : 0 < m*n) (hL : 0 < L)
    (h : ∀ k, Real.sqrt (∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2) ≤ (L : ℝ))
    (t : ℝ) (ht : 0 < t) :
    let ν := GaussianMeasure.stdGaussianE (m*n)
    let f := fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))
    (ν {u | t ≤ |f u - ∫ v, f v ∂ν|}).toReal ≤
      2 * Real.exp (-t^2 / (2 * (L : ℝ)^2)) := by
  exact GaussianLipConcen.gaussian_lipschitz_concentration hd hL
    (matrix_euclidean A x y h) t ht

#print axioms matrix_centered_gaussian_tail
end APSS

namespace APSS

theorem matrix_centered_gaussian_tail_one_sided {m n : ℕ} {κ : Type*} [Nonempty κ]
    (A : Fin m → Fin n → ℝ) (x : κ → Fin n → ℝ) (y : κ → Fin m → ℝ)
    {L : ℝ≥0} (hd : 0 < m*n) (hL : 0 < L)
    (h : ∀ k, Real.sqrt (∑ i, (y k i)^2 * rowSquare A (x k) i ^ 2) ≤ (L : ℝ))
    (t : ℝ) (ht : 0 < t) :
    let ν := GaussianMeasure.stdGaussianE (m*n)
    let f := fun u : EuclideanSpace ℝ (Fin (m*n)) =>
      testSup (matrixTest A x y) (fun ij => u (finProdFinEquiv ij))
    (ν {u | t ≤ f u - ∫ v, f v ∂ν}).toReal ≤
      Real.exp (-t^2 / (2 * (L : ℝ)^2)) := by
  exact GaussianLipConcen.gaussian_lipschitz_concentration_one_sided hd hL
    (matrix_euclidean A x y h) t ht

#print axioms matrix_centered_gaussian_tail_one_sided
end APSS

noncomputable section
open MeasureTheory ProbabilityTheory Real GaussianMeasure
open scoped NNReal
namespace APSS

def rankLog (j : ℕ) := Real.log ((j : ℝ) + 2)

theorem rank_lower (j : ℕ) : 1 ≤ 2 * rankLog j := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ (j:ℝ)+2 by simp)
  unfold rankLog
  linarith [Real.log_two_gt_d9]

theorem ranked_pointwise (j : ℕ) {K : ℝ} (hk : 0 < K) (x : ℝ) :
    max x 0 ≤ 2*K + K * Real.exp (2*rankLog j/K*x - 4*rankLog j) := by
  apply max_le _ (by positivity)
  by_cases h : x ≤ 2*K
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have a := mul_le_mul_of_nonneg_right (rank_lower j) (sub_nonneg.mpr (le_of_not_ge h))
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    (2*rankLog j/K*x - 4*rankLog j)) hk.le
  have e : K * (2*rankLog j/K*x - 4*rankLog j + 1) =
      2*rankLog j*(x-2*K) + K := by field_simp; ring
  rw [e] at b
  linarith

theorem ranked_variance (j : ℕ) {K L : ℝ} (hk : 0 < K)
    (hv : L^2 * rankLog j ≤ K^2) :
    (2*rankLog j/K)^2 * L^2 / 2 ≤ 2*rankLog j := by
  have hj : 0 ≤ rankLog j := by linarith [rank_lower j]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hv hj]

def rankWeight (j : ℕ) := 1 / ((j:ℝ)+1) - 1 / (((j+1 : ℕ):ℝ)+1)

theorem rank_weight (j : ℕ) : Real.exp (-2 * rankLog j) ≤ rankWeight j := by
  rw [show -2 * rankLog j = -(rankLog j + rankLog j) by ring,
    Real.exp_neg,Real.exp_add,rankLog,Real.exp_log (by positivity)]
  unfold rankWeight
  push_cast
  field_simp
  nlinarith

theorem rank_total (m : ℕ) : (∑ j : Fin m, rankWeight j.val) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range rankWeight m]
  unfold rankWeight
  rw [Finset.sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1))]
  simp only [Nat.cast_zero,zero_add,div_one]
  exact sub_le_self _ (by positivity)

variable {n : ℕ}
abbrev GSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
def centered (f : GSpace n → ℝ) (x : GSpace n) := f x - ∫ y, f y ∂stdGaussianE n
def rankEnvelope (j : ℕ) (K : ℝ) (f : GSpace n → ℝ) (x : GSpace n) :=
  Real.exp (2*rankLog j/K*centered f x - 4*rankLog j)

theorem envelope_bound (hn : 0 < n) (j : ℕ) {K : ℝ} (hk : 0 < K)
    {L : ℝ≥0} (hL : 0 < L) {f : GSpace n → ℝ} (hf : LipschitzWith L f)
    (hv : (L:ℝ)^2 * rankLog j ≤ K^2) :
    Integrable (rankEnvelope j K f) (stdGaussianE n) ∧
    (∫ x, rankEnvelope j K f x ∂stdGaussianE n) ≤ rankWeight j := by
  let μ := stdGaussianE n
  letI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  let t := 2*rankLog j/K
  have hi : Integrable (fun x => Real.exp (t * centered f x)) μ :=
    GaussianLipConcen.lipschitz_exp_centered_integrable_E hf t
  have he : rankEnvelope j K f = fun x => Real.exp (t * centered f x) / Real.exp (4*rankLog j) := by
    funext x
    exact Real.exp_sub _ _
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  have hc : cgf (centered f) μ t ≤ 2*rankLog j :=
    (GaussianLipConcen.lipschitz_cgf_bound hn hL hf t).trans (ranked_variance j hk hv)
  rw [integral_div]
  change mgf (centered f) μ t / _ ≤ _
  rw [← exp_cgf hi,← Real.exp_sub]
  exact (Real.exp_le_exp.mpr (by linarith : cgf (centered f) μ t - 4*rankLog j ≤
    -2*rankLog j)).trans (rank_weight j)

def positiveMaximum {m : ℕ} [Nonempty (Fin m)] (f : Fin m → GSpace n → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j x => max (centered (f j) x) 0)

/-- The ranked maximal inequality (vhmax), with the rank starting at one. -/
theorem ranked_gaussian_maximum {m : ℕ} [Nonempty (Fin m)] (hn : 0 < n)
    (f : Fin m → GSpace n → ℝ) (L : Fin m → ℝ≥0)
    (hL : ∀ j, 0 < L j) (hf : ∀ j, LipschitzWith (L j) (f j))
    {K : ℝ} (hk : 0 < K) (hv : ∀ j, (L j:ℝ)^2 * rankLog j.val ≤ K^2) :
    Integrable (positiveMaximum f) (stdGaussianE n) ∧
    (∫ x, positiveMaximum f x ∂stdGaussianE n) ≤ 3*K := by
  let μ := stdGaussianE n
  letI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  let w := fun j : Fin m => rankEnvelope j.val K (f j)
  have hw (j) : Integrable (w j) μ ∧ (∫ x, w j x ∂μ) ≤ rankWeight j.val :=
    envelope_bound hn j.val hk (hL j) (hf j) (hv j)
  have hi : Integrable (fun x => ∑ j, w j x) μ :=
    integrable_finsetSum _ fun j _ => (hw j).1
  have hm : Measurable (positiveMaximum f) := by
    apply Finset.measurable_sup'
    intro j _
    exact ((hf j).continuous.measurable.sub measurable_const).max measurable_const
  have h0 (x) : 0 ≤ positiveMaximum f x := by
    rw [positiveMaximum,Finset.sup'_apply]
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin m))
    exact (le_max_right _ _).trans (Finset.le_sup' (fun i => max (centered (f i) x) 0)
      (Finset.mem_univ j))
  have hb (x) : positiveMaximum f x ≤ 2*K + K * ∑ j, w j x := by
    rw [positiveMaximum,Finset.sup'_apply]
    apply Finset.sup'_le
    intro j _
    exact (ranked_pointwise j.val hk (centered (f j) x)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun i => w i x) (fun i _ => (Real.exp_pos _).le)
          (Finset.mem_univ j)) hk.le))
  have hg : Integrable (fun x => 2*K + K * ∑ j, w j x) μ :=
    (integrable_const _).add (hi.const_mul K)
  have hp : Integrable (positiveMaximum f) μ := by
    apply hg.mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hb x
  refine ⟨hp,(integral_mono hp hg hb).trans ?_⟩
  rw [integral_add (integrable_const _) (hi.const_mul K),integral_const,integral_const_mul,
    integral_finsetSum _ (fun i _ => (hw i).1)]
  simp only [probReal_univ,one_smul]
  have hs : (∑ i, ∫ x, w i x ∂μ) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => (hw i).2).trans (rank_total m)
  linarith [mul_le_mul_of_nonneg_left hs hk.le]

#print axioms rank_lower
#print axioms ranked_pointwise
#print axioms ranked_variance
#print axioms rank_weight
#print axioms rank_total
#print axioms envelope_bound
#print axioms ranked_gaussian_maximum

/-- Rank estimate for a block of cardinality h in the net construction. -/
theorem block_rank_bound (j : ℕ) {σ h L C t u θ : ℝ}
    (hh : 1 ≤ h) (hr : (j:ℝ)+1 ≤ h * Real.exp (L+C*t*u*h))
    (hL : σ^2 * L ≤ 1) (hs : h * σ^2 ≤ Real.exp (-θ*u))
    (hc : 0 ≤ C*t*u) :
    σ^2 * rankLog j ≤ 1 + (C*t*u+1) * Real.exp (-θ*u) := by
  have hh' : 0 < h := by linarith
  have ha : (j:ℝ)+2 ≤ 2*h * Real.exp (L+C*t*u*h) := by
    nlinarith [(show (0:ℝ) ≤ (j:ℝ) by positivity)]
  have hb := Real.log_le_log (by positivity) ha
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by norm_num) hh'.ne'] at hb
  have hl : rankLog j ≤ L+(C*t*u+1)*h := by
    unfold rankLog
    linarith [Real.log_le_sub_one_of_pos hh',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg σ)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ C*t*u+1 by linarith)]

#print axioms block_rank_bound

theorem block_gaussian_maximum {m : ℕ} [Nonempty (Fin m)] (hn : 0 < n)
    (f : Fin m → GSpace n → ℝ) (σ : Fin m → ℝ≥0) (h : Fin m → ℝ)
    (hσ : ∀ j, 0 < σ j) (hf : ∀ j, LipschitzWith (σ j) (f j))
    {L C t u θ : ℝ} (hc : 0 ≤ C*t*u)
    (hh : ∀ j, 1 ≤ h j) (hr : ∀ j : Fin m, (j.val:ℝ)+1 ≤ h j * Real.exp (L+C*t*u*h j))
    (hL : ∀ j, (σ j:ℝ)^2 * L ≤ 1)
    (hs : ∀ j, h j * (σ j:ℝ)^2 ≤ Real.exp (-θ*u)) :
    (∫ x, positiveMaximum f x ∂stdGaussianE n) ≤
      3 * Real.sqrt (1 + (C*t*u+1) * Real.exp (-θ*u)) := by
  have ha : 0 < 1 + (C*t*u+1) * Real.exp (-θ*u) := by positivity
  apply (ranked_gaussian_maximum hn f σ hσ hf (Real.sqrt_pos.mpr ha) ?_).2
  intro j
  rw [Real.sq_sqrt ha.le]
  exact block_rank_bound j.val (hh j) (hr j) (hL j) (hs j) hc

#print axioms block_gaussian_maximum
end APSS

namespace APSS
open MeasureTheory GaussianMeasure
open scoped NNReal

/-- Simultaneous centered deviations for matrix suprema evaluated on one Gaussian vector. -/
theorem ranked_matrix_maximum {m n M : ℕ} [Nonempty (Fin M)] {κ : Type*} [Nonempty κ]
    (hd : 0 < m*n) (A : Fin M → Fin m → Fin n → ℝ)
    (x : Fin M → κ → Fin n → ℝ) (y : Fin M → κ → Fin m → ℝ)
    (L : Fin M → ℝ≥0) (hL : ∀ j, 0 < L j)
    (ha : ∀ j k, Real.sqrt (∑ i, (y j k i)^2 * rowSquare (A j) (x j k) i ^ 2) ≤ (L j : ℝ))
    {K : ℝ} (hk : 0 < K) (hv : ∀ j, (L j:ℝ)^2 * rankLog j.val ≤ K^2) :
    let f := fun j (u : GSpace (m*n)) =>
      testSup (matrixTest (A j) (x j) (y j)) (fun ij => u (finProdFinEquiv ij))
    (∫ u, positiveMaximum f u ∂stdGaussianE (m*n)) ≤ 3*K := by
  intro f
  exact (ranked_gaussian_maximum hd f L hL
    (fun j => matrix_euclidean (A j) (x j) (y j) (ha j)) hk hv).2

#print axioms ranked_matrix_maximum
end APSS

namespace APSS
open MeasureTheory GaussianMeasure
open scoped NNReal

/-- Removing the centering costs only the common upper bound for the means. -/
theorem ranked_uncentered_maximum {n m : ℕ} [Nonempty (Fin m)] (hn : 0 < n)
    (f : Fin m → GSpace n → ℝ) (L : Fin m → ℝ≥0)
    (hL : ∀ j, 0 < L j) (hf : ∀ j, LipschitzWith (L j) (f j))
    {K γ : ℝ} (hk : 0 < K) (hv : ∀ j, (L j:ℝ)^2 * rankLog j.val ≤ K^2)
    (hmean : ∀ j, (∫ x, f j x ∂stdGaussianE n) ≤ γ)
    (hpos : ∀ j x, 0 ≤ f j x) :
    let F := Finset.univ.sup' Finset.univ_nonempty f
    Integrable F (stdGaussianE n) ∧ (∫ x, F x ∂stdGaussianE n) ≤ γ + 3*K := by
  intro F
  let μ := stdGaussianE n
  letI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  obtain ⟨hi,he⟩ := ranked_gaussian_maximum hn f L hL hf hk hv
  have hm : Measurable F := Finset.measurable_sup' _ (fun j _ => (hf j).continuous.measurable)
  have h0 (x) : 0 ≤ F x := by
    unfold F
    rw [Finset.sup'_apply]
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin m))
    exact (hpos j x).trans (Finset.le_sup' (fun i => f i x) (Finset.mem_univ j))
  have hb (x) : F x ≤ γ + positiveMaximum f x := by
    unfold F positiveMaximum
    rw [Finset.sup'_apply,Finset.sup'_apply]
    apply Finset.sup'_le
    intro j hj
    have h := (le_max_left (centered (f j) x) 0).trans
      (Finset.le_sup' (fun i => max (centered (f i) x) 0) hj)
    unfold centered at h
    exact (sub_le_iff_le_add'.mp h).trans (add_le_add (hmean j) le_rfl)
  have hg : Integrable (fun x => γ + positiveMaximum f x) μ := (integrable_const _).add hi
  have hF : Integrable F μ := hg.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hb x)
  refine ⟨hF,(integral_mono hF hg hb).trans ?_⟩
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl he

#print axioms ranked_uncentered_maximum
end APSS
