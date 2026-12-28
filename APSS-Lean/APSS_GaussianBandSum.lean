import APSS_GaussianFixedMeans

open MeasureTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Uniform dyadic truncation scales, with mesh doubling at every step. -/
def bandScale (L : ℝ) (j : ℕ) : ℝ := (2:ℝ)^j * Real.log L/2

theorem bandScale_succ (L : ℝ) (j : ℕ) : bandScale L (j+1) = 2*bandScale L j := by
  simp only [bandScale,pow_succ]
  ring

theorem bandScale_pos {L : ℝ} (hL : 1 < L) (j : ℕ) :
    0 < bandScale L j := by
  unfold bandScale
  exact div_pos (mul_pos (by positivity) (Real.log_pos hL)) (by norm_num)

/-- Retain only the entries of modulus at most exp(-u). -/
def smallScalar (u a : ℝ) : ℝ := if |a| ≤ Real.exp (-u) then a else 0

/-- The band from the manuscript, open at its smaller endpoint. -/
def bandScalar (u a : ℝ) : ℝ :=
  if Real.exp (-2*u) < |a| ∧ |a| ≤ Real.exp (-u) then a else 0

theorem bandScalar_sub_small {u a : ℝ} (hu : 0 ≤ u) :
    bandScalar u a = smallScalar u a - smallScalar (2*u) a := by
  have hle : Real.exp (-2*u) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  unfold bandScalar smallScalar
  rw [show -(2*u) = -2*u by ring]
  by_cases h : |a| ≤ Real.exp (-u)
  · by_cases h' : |a| ≤ Real.exp (-2*u)
    · rw [if_neg (fun k => (not_lt_of_ge h') k.1),if_pos h,if_pos h',sub_self]
    · rw [if_pos ⟨lt_of_not_ge h',h⟩,if_pos h,if_neg h',sub_zero]
  · have h' : ¬ |a| ≤ Real.exp (-2*u) := fun h' => h (h'.trans hle)
    rw [if_neg (fun k => h k.2),if_neg h,if_neg h',sub_zero]

theorem smallScalar_abs_le (u a : ℝ) : |smallScalar u a| ≤ |a| := by
  unfold smallScalar
  split <;> simp

theorem bandScalar_abs_le (u a : ℝ) : |bandScalar u a| ≤ |a| := by
  unfold bandScalar
  split <;> simp

theorem smallScalar_abs_cap (u a : ℝ) : |smallScalar u a| ≤ Real.exp (-u) := by
  unfold smallScalar
  split
  · assumption
  · simpa using (Real.exp_pos (-u)).le

theorem bandScalar_abs_cap (u a : ℝ) : |bandScalar u a| ≤ Real.exp (-u) := by
  unfold bandScalar
  split
  · exact (by assumption : Real.exp (-2*u) < |a| ∧ |a| ≤ Real.exp (-u)).2
  · simpa using (Real.exp_pos (-u)).le

theorem bandScalar_abs_lower (u a : ℝ) (h : bandScalar u a ≠ 0) :
    Real.exp (-2*u) ≤ |bandScalar u a| := by
  unfold bandScalar at *
  by_cases hh : Real.exp (-2*u) < |a| ∧ |a| ≤ Real.exp (-u)
  · rw [if_pos hh]
    exact hh.1.le
  · rw [if_neg hh] at h
    exact (h rfl).elim

/-- The exact partition, including zero entries and the threshold endpoints. -/
theorem dyadic_scalar_partition {L a : ℝ} (hL : 1 < L)
    (ha : |a| ≤ Real.exp (-bandScale L 0)) (J : ℕ) :
    a = smallScalar (bandScale L J) a + ∑ j ∈ Finset.range J, bandScalar (bandScale L j) a := by
  have he (j : ℕ) : bandScalar (bandScale L j) a =
      smallScalar (bandScale L j) a - smallScalar (bandScale L (j+1)) a := by
    rw [bandScale_succ,bandScalar_sub_small (bandScale_pos hL j).le]
  simp_rw [he]
  rw [Finset.sum_range_sub']
  simp [smallScalar,ha]

def bandMatrix {m n : ℕ} (A : Fin m → Fin n → ℝ) (u : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => bandScalar u (A i j)

def smallMatrix {m n : ℕ} (A : Fin m → Fin n → ℝ) (u : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => smallScalar u (A i j)

theorem dyadic_matrix_partition {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {L : ℝ} (hL : 1 < L) (ha : ∀ i j, |A i j| ≤ Real.exp (-bandScale L 0)) (J : ℕ) :
    A = smallMatrix A (bandScale L J) + ∑ j ∈ Finset.range J, bandMatrix A (bandScale L j) := by
  funext i k
  simpa only [Pi.add_apply,Finset.sum_apply,smallMatrix,bandMatrix] using
    dyadic_scalar_partition hL (ha i k) J

/-- Every power sum decreases under masking or entrywise modulus reduction. -/
theorem entry_power_sum_mono {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 ≤ s)
    (a b : ι → ℝ) (h : ∀ i, |b i| ≤ |a i|) :
    ∑ i, |b i|^s ≤ ∑ i, |a i|^s :=
  Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hs

theorem rowSquare_mono_entries {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (h : ∀ i j, |B i j| ≤ |A i j|) (x : Fin n → ℝ) (i : Fin m) :
    rowSquare B x i ≤ rowSquare A x i := by
  unfold rowSquare
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  have hh := mul_le_mul_of_nonneg_right (h i j) (abs_nonneg (x j))
  rw [← abs_mul,← abs_mul] at hh
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem rowSquare_power_sum_mono {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (h : ∀ i j, |B i j| ≤ |A i j|) (x : Fin n → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    ∑ i, (rowSquare B x i)^q ≤ ∑ i, (rowSquare A x i)^q :=
  Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (rowSquare_mono_entries A B h x i) hq

/-- The weak-variance column normalization is preserved by masking. -/
theorem column_norm_mono_entries {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (h : ∀ i j, |B i j| ≤ |A i j|) {s : ℝ} (hs : 0 < s) (j : Fin n) :
    (∑ i, |B i j|^s)^(1/s) ≤ (∑ i, |A i j|^s)^(1/s) :=
  Real.rpow_le_rpow (by positivity) (entry_power_sum_mono hs.le _ _ (fun i => h i j))
    (div_nonneg zero_le_one hs.le)

/-- At the final dyadic scale, the Euclidean column norm of the small-entry
residue has the exact L^{-2} bound needed in the grid estimate. -/
theorem smallMatrix_column_energy {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {q L : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (hL : 1 < L)
    (hcol : ∀ j, ∑ i, |A i j|^q ≤ 1)
    (J : ℕ) (hJ : 4/(1-q/2) ≤ (2:ℝ)^J) (j : Fin n) :
    Real.sqrt (∑ i, (smallMatrix A (bandScale L J) i j)^2) ≤ L^(-2:ℝ) := by
  let θ := 1-q/2
  let u := bandScale L J
  let B := smallMatrix A u
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hlog := Real.log_pos hL
  have hj : 4 ≤ (2:ℝ)^J*θ := (div_le_iff₀ hθ).mp hJ
  have hθu : 2*Real.log L ≤ θ*u := by
    dsimp [u,bandScale]
    nlinarith [mul_le_mul_of_nonneg_right hj hlog.le]
  have hBc : ∑ i, |B i j|^q ≤ 1 :=
    (entry_power_sum_mono hq0.le _ _ (fun i => smallScalar_abs_le u (A i j))).trans (hcol j)
  have H := small_entries_column_energy (fun i => B i j) q u hq0 hq2
    (fun i => smallScalar_abs_cap u (A i j)) hBc
  refine (Real.sqrt_le_sqrt H).trans ?_
  have he : -(2-q)*u ≤ -4*Real.log L := by
    dsimp [θ] at hθu
    linarith
  refine (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr he)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.rpow_def_of_pos (by linarith : 0 < L)]
  congr 1
  ring

/-- A bilinear test of a matrix is bounded by the concrete operator norm. -/
theorem massBilinear_le_operator {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1) :
    |massBilinear B x y| ≤ matrixOperator p q B := by
  refine (massBilinear_le_output B x y hqv hy).trans ?_
  unfold matrixOperator
  apply Real.rpow_le_rpow (by positivity) _ (div_nonneg zero_le_one hqv.left_pos.le)
  exact le_csSup (matrixPowerSup_bdd hp hqv.left_pos.le B)
    (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)

/-- Additivity of the bilinear form in its matrix parameter. -/
theorem massBilinear_add_matrix {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    massBilinear (A+B) x y = massBilinear A x y + massBilinear B x y := by
  simp only [massBilinear,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem matrixOperator_add_le {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) :
    matrixOperator p q (A+B) ≤ matrixOperator p q A + matrixOperator p q B := by
  apply matrixOperator_le_of_massBilinear _ hp hqv
    (add_nonneg (matrixOperator_nonneg hp hqv.left_pos _) (matrixOperator_nonneg hp hqv.left_pos _))
  intro x y hx hy
  rw [massBilinear_add_matrix]
  exact (abs_add_le _ _).trans (add_le_add
    (massBilinear_le_operator A hp hqv x y hx hy) (massBilinear_le_operator B hp hqv x y hx hy))

theorem matrixOperator_zero {m n : ℕ} {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) :
    matrixOperator p q (0 : Fin m → Fin n → ℝ) = 0 := by
  apply le_antisymm _ (matrixOperator_nonneg hp hqv.left_pos _)
  apply matrixOperator_le_of_massBilinear _ hp hqv le_rfl
  simp [massBilinear]

theorem matrixOperator_finset_sum_le {ι : Type*} {m n : ℕ}
    (S : Finset ι) (A : ι → Fin m → Fin n → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) :
    matrixOperator p q (∑ i ∈ S, A i) ≤ ∑ i ∈ S, matrixOperator p q (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [matrixOperator_zero hp hqv]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (matrixOperator_add_le _ _ hp hqv).trans (add_le_add le_rfl ih)

theorem gaussianMatrix_add {m n : ℕ} (A B : Fin m → Fin n → ℝ) (w : GSpace (m*n)) :
    gaussianMatrix (A+B) w = gaussianMatrix A w + gaussianMatrix B w := by
  funext i j
  simp [gaussianMatrix,add_mul]

theorem gaussianMatrix_sum {ι : Type*} {m n : ℕ} (S : Finset ι)
    (A : ι → Fin m → Fin n → ℝ) (w : GSpace (m*n)) :
    gaussianMatrix (∑ i ∈ S, A i) w = ∑ i ∈ S, gaussianMatrix (A i) w := by
  funext i j
  simp [gaussianMatrix,Finset.sum_mul]

/-- All bands use the same Gaussian vector. The sum bound needs no extra
independence between bands, and integrability of the full norm follows from
integrability of the component norms. -/
theorem gaussian_operator_integral_partition {ι : Type*} {m n : ℕ}
    (S : Finset ι) (A : Fin m → Fin n → ℝ) (R : Fin m → Fin n → ℝ)
    (B : ι → Fin m → Fin n → ℝ) (hA : A = R + ∑ i ∈ S, B i)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hR : Integrable (fun w => matrixOperator p q (gaussianMatrix R w)) (stdGaussianE (m*n)))
    (hB : ∀ i ∈ S, Integrable (fun w => matrixOperator p q (gaussianMatrix (B i) w)) (stdGaussianE (m*n))) :
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
      (∫ w, matrixOperator p q (gaussianMatrix R w) ∂stdGaussianE (m*n)) +
        ∑ i ∈ S, (∫ w, matrixOperator p q (gaussianMatrix (B i) w) ∂stdGaussianE (m*n)) := by
  let μ := stdGaussianE (m*n)
  let F := fun w => matrixOperator p q (gaussianMatrix A w)
  let G := fun w => matrixOperator p q (gaussianMatrix R w) +
      ∑ i ∈ S, matrixOperator p q (gaussianMatrix (B i) w)
  have hGi : Integrable G μ := hR.add (integrable_finsetSum _ hB)
  have hdom (w : GSpace (m*n)) : F w ≤ G w := by
    dsimp [F,G]
    rw [hA,gaussianMatrix_add,gaussianMatrix_sum]
    exact (matrixOperator_add_le _ _ hp hqv).trans
      (add_le_add le_rfl (matrixOperator_finset_sum_le S _ hp hqv))
  have hm : Measurable F := matrixOperator_measurable hp hqv.left_pos _ (gaussianMatrix_measurable A)
  have hFi : Integrable F μ := hGi.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (matrixOperator_nonneg hp hqv.left_pos _)]
      exact hdom w)
  refine ⟨hFi,(integral_mono hFi hGi hdom).trans_eq ?_⟩
  dsimp [G]
  rw [integral_add hR (integrable_finsetSum _ hB),integral_finsetSum _ hB]

#print axioms bandScale_succ
#print axioms bandScale_pos
#print axioms bandScalar_sub_small
#print axioms smallScalar_abs_le
#print axioms bandScalar_abs_le
#print axioms smallScalar_abs_cap
#print axioms bandScalar_abs_cap
#print axioms bandScalar_abs_lower
#print axioms dyadic_scalar_partition
#print axioms dyadic_matrix_partition
#print axioms entry_power_sum_mono
#print axioms rowSquare_mono_entries
#print axioms rowSquare_power_sum_mono
#print axioms column_norm_mono_entries
#print axioms smallMatrix_column_energy
#print axioms massBilinear_le_operator
#print axioms massBilinear_add_matrix
#print axioms matrixOperator_add_le
#print axioms matrixOperator_zero
#print axioms matrixOperator_finset_sum_le
#print axioms gaussianMatrix_add
#print axioms gaussianMatrix_sum
#print axioms gaussian_operator_integral_partition
end
end APSS
