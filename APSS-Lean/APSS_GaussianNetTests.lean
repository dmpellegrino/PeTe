import APSS_GaussianNetIndex

open MeasureTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

abbrev CappedTest (d : ℕ) (p c : ℝ) :=
  {x : Fin d → ℝ // cappedPowerBall p c x}

theorem cappedTest_nonempty (d : ℕ) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    Nonempty (CappedTest d p c) :=
  ⟨⟨0,by simp [cappedPowerBall,Real.zero_rpow hp.ne',hc]⟩⟩

/-- The random matrix uses the same Euclidean-coordinate indexing for both
column and row tests, including the transposed bilinear form. -/
def gaussianMatrix {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (w : GSpace (m*n)) : Fin m → Fin n → ℝ :=
  fun i j => B i j * w (finProdFinEquiv (i,j))

theorem gaussianMatrix_measurable {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    Measurable (fun w => gaussianMatrix B w i j) := by
  unfold gaussianMatrix
  fun_prop

theorem gaussianBilinear_eq {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (w : GSpace (m*n)) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ ij : Fin m × Fin n, B ij.1 ij.2 * x ij.2 * y ij.1 * w (finProdFinEquiv ij)) =
      massBilinear (gaussianMatrix B w) x y := by
  rw [Fintype.sum_prod_type,massBilinear,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold gaussianMatrix
  ring

theorem massBilinear_transpose {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    massBilinear (fun j i => B i j) y x = massBilinear B x y := by
  rw [massBilinear,massBilinear,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual one-sided supremum associated with a net point of either side. -/
def netGaussianTest {m n : ℕ} (B : Fin m → Fin n → ℝ) (p v R : ℝ) :
    TwoSidedNetPair m n → GSpace (m*n) → ℝ
  | .inl a => gaussianTruncatedSup B
        (fun _ : CappedTest m v (R/(a.1.card:ℝ)) => a.2) (fun y => y.val)
  | .inr a => gaussianTruncatedSup B
        (fun x : CappedTest n p (R/(a.1.card:ℝ)) => x.val) (fun _ => a.2)

/-- With both vectors in power-unit balls, the defining supremum is bounded
above by a finite sum of entry magnitudes. -/
theorem gaussianTruncatedSup_bdd {m n : ℕ} {η : Type*}
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    {p v : ℝ} (hp : 0 < p) (hv : 0 < v)
    (hx : ∀ k, ∑ j, |x k j|^p ≤ 1) (hy : ∀ k, ∑ i, |y k i|^v ≤ 1)
    (w : GSpace (m*n)) :
    BddAbove (Set.range fun k => |∑ ij : Fin m × Fin n,
      B ij.1 ij.2 * x k ij.2 * y k ij.1 * w (finProdFinEquiv ij)|) := by
  refine ⟨∑ ij : Fin m × Fin n, |B ij.1 ij.2 * w (finProdFinEquiv ij)|, ?_⟩
  rintro _ ⟨k,rfl⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro ij _
  have hx1 := matrixTest_abs_le_one hp (⟨x k,hx k⟩ : MatrixTestBall n p) ij.2
  have hy1 := matrixTest_abs_le_one hv (⟨y k,hy k⟩ : MatrixTestBall m v) ij.1
  simp only [abs_mul]
  calc
    _ = (|B ij.1 ij.2| * |w (finProdFinEquiv ij)|)*(|x k ij.2| * |y k ij.1|) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (mul_le_one₀ hx1 (abs_nonneg _) hy1)

theorem gaussianTruncatedSup_member_le {m n : ℕ} {η : Type*}
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    {p v : ℝ} (hp : 0 < p) (hv : 0 < v)
    (hx : ∀ k, ∑ j, |x k j|^p ≤ 1) (hy : ∀ k, ∑ i, |y k i|^v ≤ 1)
    (w : GSpace (m*n)) (k : η) :
    |massBilinear (gaussianMatrix B w) (x k) (y k)| ≤ gaussianTruncatedSup B x y w := by
  rw [← gaussianBilinear_eq]
  exact le_ciSup (gaussianTruncatedSup_bdd B x y hp hv hx hy w) k

/-- Every actual column test lies below its associated Gaussian supremum. -/
theorem netGaussianTest_column_le {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p v R : ℝ} (hp : 0 < p) (hv : 0 < v) (a : NetPair (Fin n))
    (ha : supportedCappedBall a.1 p (R/(a.1.card:ℝ)) a.2)
    (y : Fin m → ℝ) (hy : cappedPowerBall v (R/(a.1.card:ℝ)) y)
    (w : GSpace (m*n)) :
    |massBilinear (gaussianMatrix B w) a.2 y| ≤ netGaussianTest B p v R (.inl a) w := by
  exact gaussianTruncatedSup_member_le B (fun _ : CappedTest m v (R/(a.1.card:ℝ)) => a.2)
    (fun y => y.val) hp hv (fun _ => ha.2.1) (fun y => y.property.1) w ⟨y,hy⟩

/-- Every actual row test lies below its associated Gaussian supremum, with
no change in the coordinate indexing of the common Gaussian space. -/
theorem netGaussianTest_row_le {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p v R : ℝ} (hp : 0 < p) (hv : 0 < v) (a : NetPair (Fin m))
    (ha : supportedCappedBall a.1 v (R/(a.1.card:ℝ)) a.2)
    (x : Fin n → ℝ) (hx : cappedPowerBall p (R/(a.1.card:ℝ)) x)
    (w : GSpace (m*n)) :
    |massBilinear (fun j i => gaussianMatrix B w i j) a.2 x| ≤ netGaussianTest B p v R (.inr a) w := by
  rw [massBilinear_transpose]
  exact gaussianTruncatedSup_member_le B (fun x : CappedTest n p (R/(a.1.card:ℝ)) => x.val)
    (fun _ => a.2) hp hv (fun x => x.property.1) (fun _ => ha.2.1) w ⟨x,hx⟩

theorem netGaussianTest_nonneg {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p v R : ℝ} (hp : 0 < p) (hv : 0 < v) (hR : 0 ≤ R)
    (Nc : Finset (Fin n) → Finset (Fin n → ℝ))
    (Nr : Finset (Fin m) → Finset (Fin m → ℝ))
    (hNc : ∀ S, S.Nonempty → ∀ z ∈ Nc S, supportedCappedBall S p (R/(S.card:ℝ)) z)
    (hNr : ∀ S, S.Nonempty → ∀ z ∈ Nr S, supportedCappedBall S v (R/(S.card:ℝ)) z)
    (a : twoSidedNetPairs B Nc Nr) (w : GSpace (m*n)) :
    0 ≤ netGaussianTest B p v R a.val w := by
  rcases a with ⟨a,ha⟩
  cases a with
  | inl a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inl_mem_disjSum.mp ha)
    obtain ⟨y⟩ := cappedTest_nonempty m hv (div_nonneg hR (Nat.cast_nonneg _))
    exact (abs_nonneg _).trans (netGaussianTest_column_le B hp hv a (hNc _ hs _ hz)
      y.val y.property w)
  | inr a =>
    obtain ⟨hs,hc,hz⟩ := (mem_connectedNetPairs _ _ _).1 (Finset.inr_mem_disjSum.mp ha)
    obtain ⟨x⟩ := cappedTest_nonempty n hp (div_nonneg hR (Nat.cast_nonneg _))
    exact (abs_nonneg _).trans (netGaussianTest_row_le B hp hv a (hNr _ hs _ hz)
      x.val x.property w)

#print axioms cappedTest_nonempty
#print axioms gaussianMatrix_measurable
#print axioms gaussianBilinear_eq
#print axioms massBilinear_transpose
#print axioms gaussianTruncatedSup_bdd
#print axioms gaussianTruncatedSup_member_le
#print axioms netGaussianTest_column_le
#print axioms netGaussianTest_row_le
#print axioms netGaussianTest_nonneg
end
end APSS
