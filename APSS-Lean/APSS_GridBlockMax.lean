import APSS_GaussianUniformReduction
import APSS_RowIndependence

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory GaussianMeasure
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Maximum coordinate modulus on a finite set, including the empty set. -/
def absMaxOn {ι : Type*} (S : Finset ι) (z : ι → ℝ) : ℝ :=
  ↑(S.sup fun i => (|z i|).toNNReal)

theorem absMaxOn_nonneg {ι : Type*} (S : Finset ι) (z : ι → ℝ) :
    0 ≤ absMaxOn S z := NNReal.coe_nonneg _

theorem absMaxOn_empty {ι : Type*} (z : ι → ℝ) : absMaxOn ∅ z = 0 := by
  simp [absMaxOn]

theorem abs_le_absMaxOn {ι : Type*} (S : Finset ι) (z : ι → ℝ) {i : ι}
    (hi : i ∈ S) : |z i| ≤ absMaxOn S z := by
  unfold absMaxOn
  rw [← Real.toNNReal_le_iff_le_coe]
  exact Finset.le_sup (f := fun j => (|z j|).toNNReal) hi

theorem absMaxOn_le {ι : Type*} (S : Finset ι) (z : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ i ∈ S, |z i| ≤ b) : absMaxOn S z ≤ b := by
  unfold absMaxOn
  rw [← Real.coe_toNNReal b hb, NNReal.coe_le_coe]
  exact Finset.sup_le fun i hi => Real.toNNReal_le_toNNReal (h i hi)

theorem absMaxOn_mono {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ S, |x i| ≤ |y i|) : absMaxOn S x ≤ absMaxOn S y :=
  absMaxOn_le S x (absMaxOn_nonneg S y) fun i hi => (h i hi).trans (abs_le_absMaxOn S y hi)

theorem absMaxOn_sub_le {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    |absMaxOn S y - absMaxOn S x| ≤ absMaxOn S (fun i => y i-x i) := by
  have h1 : absMaxOn S y ≤ absMaxOn S x + absMaxOn S (fun i => y i-x i) := by
    apply absMaxOn_le S y (add_nonneg (absMaxOn_nonneg _ _) (absMaxOn_nonneg _ _))
    intro i hi
    calc
      |y i| = |x i + (y i-x i)| := by congr 1; ring
      _ ≤ |x i| + |y i-x i| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_le_absMaxOn S x hi) (abs_le_absMaxOn S (fun i => y i-x i) hi)
  have h2 : absMaxOn S x ≤ absMaxOn S y + absMaxOn S (fun i => y i-x i) := by
    apply absMaxOn_le S x (add_nonneg (absMaxOn_nonneg _ _) (absMaxOn_nonneg _ _))
    intro i hi
    calc
      |x i| = |y i + -(y i-x i)| := by congr 1; ring
      _ ≤ |y i| + |-(y i-x i)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_neg]; exact add_le_add (abs_le_absMaxOn S y hi) (abs_le_absMaxOn S (fun i => y i-x i) hi)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem absMaxOn_sq_le_sum_sq {ι : Type*} (S : Finset ι) (z : ι → ℝ) :
    (absMaxOn S z)^2 ≤ ∑ i ∈ S, (z i)^2 := by
  have H : absMaxOn S z ≤ Real.sqrt (∑ i ∈ S, (z i)^2) := by
    apply absMaxOn_le S z (Real.sqrt_nonneg _)
    intro i hi
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) hi
  have hh := pow_le_pow_left₀ (absMaxOn_nonneg S z) H 2
  rwa [Real.sq_sqrt (by positivity)] at hh

/-- The blocks induced by a finite map, with empty blocks allowed. -/
def gridBlock {ι κ : Type*} [Fintype ι] [DecidableEq κ] (π : ι → κ) (h : κ) : Finset ι :=
  Finset.univ.filter fun i => π i = h

def blockMaxSum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (z : ι → ℝ) : ℝ :=
  ∑ h, absMaxOn (gridBlock π h) z

/-- The squared maximum standard deviations sum to at most the total energy. -/
theorem blockMax_energy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (δ : ι → ℝ) :
    (∑ h, (absMaxOn (gridBlock π h) δ)^2) ≤ ∑ i, (δ i)^2 := by
  calc
    _ ≤ ∑ h, ∑ i ∈ gridBlock π h, (δ i)^2 := Finset.sum_le_sum fun h _ =>
      absMaxOn_sq_le_sum_sq _ _
    _ = _ := Finset.sum_fiberwise Finset.univ π (fun i => (δ i)^2)

theorem blockMax_energy_uniform {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (δ : ι → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hδ : ∀ i, |δ i| ≤ b) :
    (∑ h, (absMaxOn (gridBlock π h) δ)^2) ≤ (Fintype.card κ:ℝ)*b^2 := by
  calc
    _ ≤ ∑ _h : κ, b^2 := Finset.sum_le_sum fun h _ =>
      pow_le_pow_left₀ (absMaxOn_nonneg _ _) (absMaxOn_le _ _ hb (fun i _ => hδ i)) 2
    _ = _ := by simp

theorem blockMax_energy_min {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (δ : ι → ℝ) :
    (∑ h, (absMaxOn (gridBlock π h) δ)^2) ≤
      min (∑ i, (δ i)^2) ((Fintype.card κ:ℝ)*(absMaxOn Finset.univ δ)^2) :=
  le_min (blockMax_energy π δ) (blockMax_energy_uniform π δ (absMaxOn_nonneg _ _)
    fun i => abs_le_absMaxOn _ _ (Finset.mem_univ i))

theorem blockMaxSum_mono {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (x y : ι → ℝ) (h : ∀ i, |x i| ≤ |y i|) :
    blockMaxSum π x ≤ blockMaxSum π y :=
  Finset.sum_le_sum fun j _ => absMaxOn_mono _ _ _ (fun i _ => h i)

theorem blockMaxSum_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (π : ι → κ) (x y : ι → ℝ) :
    |blockMaxSum π y-blockMaxSum π x| ≤ blockMaxSum π (fun i => y i-x i) := by
  unfold blockMaxSum
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ => absMaxOn_sub_le _ _ _)

/-- Forward row variances: a support of size K with all coefficients bounded by a
and column Euclidean norm bounded by C contributes total variance ≤ C² K a². -/
theorem grid_forward_variance {m n : ℕ} (A : Fin m → Fin n → ℝ) (η : Fin n → ℝ)
    (S : Finset (Fin n)) {a C : ℝ} (ha : 0 ≤ a)
    (hη : ∀ j, |η j| ≤ a) (hs : ∀ j ∉ S, η j = 0)
    (hC : ∀ j, ∑ i, (A i j)^2 ≤ C^2) :
    ∑ i, (rowSquare A η i)^2 ≤ C^2*(S.card:ℝ)*a^2 := by
  have hηsum : ∑ j, (η j)^2 ≤ (S.card:ℝ)*a^2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [hs j hj])]
    calc
      _ ≤ ∑ _j ∈ S, a^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (η j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hη j) 2
      _ = _ := by simp
  unfold rowSquare
  simp_rw [Real.sq_sqrt (by positivity : 0 ≤ ∑ j, (A _ j * η j)^2), mul_pow]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (∑ i, (A i j)^2)*(η j)^2 := by simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, C^2*(η j)^2 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)
    _ = C^2*(∑ j, (η j)^2) := by rw [Finset.mul_sum]
    _ ≤ C^2*((S.card:ℝ)*a^2) := mul_le_mul_of_nonneg_left hηsum (sq_nonneg _)
    _ = _ := by ring

/-- Transposed row variances have the uniform bound C² a². -/
theorem grid_transpose_variance {m n : ℕ} (A : Fin m → Fin n → ℝ) (η : Fin m → ℝ)
    {a C : ℝ} (ha : 0 ≤ a) (hη : ∀ i, |η i| ≤ a)
    (hC : ∀ j, ∑ i, (A i j)^2 ≤ C^2) (j : Fin n) :
    (rowSquare (fun j i => A i j) η j)^2 ≤ C^2*a^2 := by
  unfold rowSquare
  rw [Real.sq_sqrt (by positivity)]
  simp only [mul_pow]
  calc
    _ ≤ ∑ i, (A i j)^2*a^2 := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by
        rw [← sq_abs (η i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hη i) 2) (sq_nonneg _)
    _ = (∑ i, (A i j)^2)*a^2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC j) (sq_nonneg _)

#print axioms absMaxOn_nonneg
#print axioms absMaxOn_empty
#print axioms abs_le_absMaxOn
#print axioms absMaxOn_le
#print axioms absMaxOn_mono
#print axioms absMaxOn_sub_le
#print axioms absMaxOn_sq_le_sum_sq
#print axioms blockMax_energy
#print axioms blockMax_energy_uniform
#print axioms blockMax_energy_min
#print axioms blockMaxSum_mono
#print axioms blockMaxSum_sub_le
#print axioms grid_forward_variance
#print axioms grid_transpose_variance
end
end APSS
