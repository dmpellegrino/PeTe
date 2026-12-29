/- Finite expectation and weighted averaging step in Section 3. -/
import Qudit_V10_Lemma22
import Qudit_V10_ExponentArithmetic
open scoped BigOperators
open Classical
noncomputable section
namespace QuditExponentAveraging

variable {X Y I J V : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype V]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / (Fintype.card X : ℝ)

theorem avg_mono (f g : X → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (by positivity)

theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hn

theorem avg_mul_left (c : ℝ) (f : X → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_sum (f : I → X → ℝ) :
    avg (fun x => ∑ i, f i x) = ∑ i, avg (f i) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x : X => avg (fun y : Y => f (x,y))) := by
  unfold avg
  rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, Fintype.sum_prod_type, div_div]
  rw [mul_comm (Fintype.card X : ℝ)]

theorem avg_one_step (prev : X → ℝ) (next : X × Y → ℝ)
    (h : ∀ x, prev x / 3 ≤ avg (fun y : Y => next (x,y))) :
    avg prev / 3 ≤ avg next := by
  rw [avg_prod]
  have h' := avg_mono (fun x => prev x / 3) _ h
  convert h' using 1
  unfold avg
  rw [← Finset.sum_div, div_div, div_div, mul_comm]

/-- Lower bound from iteration over arbitrary finite independent choices,
    stated for any equivalent encoding of the prefix outcome space. -/
theorem iterated_average
    (X : ℕ → Type*) (Ω : ℕ → Type*) [∀ k, Fintype (X k)] [∀ k, Fintype (Ω k)]
    (e : ∀ k, X (k+1) ≃ X k × Ω k) (F : ∀ k, X k → ℝ)
    (h : ∀ k x, F k x / 3 ≤ avg (fun y : Ω k => F (k+1) ((e k).symm (x,y))))
    (j : ℕ) : avg (F 0) / (3:ℝ)^j ≤ avg (F j) := by
  apply QuditExponentArithmetic.average_iterate j (fun k => avg (F k))
  intro k
  have hstep := avg_one_step (F k) (fun p : X k × Ω k => F (k+1) ((e k).symm p)) (h k)
  convert hstep using 1
  unfold avg
  rw [Fintype.card_congr (e k)]
  congr 1
  exact Fintype.sum_equiv (e k) _ _ (fun x => by simp)

theorem weighted_avg [Nonempty X] (a w : I → ℝ) (hW : ∀ i, 0 ≤ w i)
    (n : I → X → ℝ) (j : ℕ) (M : ℝ)
    (hcomp : ∀ i, a i / (3:ℝ)^j ≤ avg (n i))
    (hobj : ∀ x, ∑ i, w i * n i x ≤ M) :
    ∑ i, w i * a i ≤ (3:ℝ)^j * M := by
  have hp : 0 < (3:ℝ)^j := by positivity
  have hsum : (∑ i, w i*a i) / (3:ℝ)^j ≤ M := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ i, w i * avg (n i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hcomp i) (hW i)
      _ = avg (fun x => ∑ i, w i * n i x) := by
        rw [avg_sum]
        simp_rw [avg_mul_left]
      _ ≤ M := by
        rw [← avg_const (X := X) M]
        exact avg_mono _ _ hobj
  have := (div_le_iff₀ hp).mp hsum
  linarith [mul_comm M ((3:ℝ)^j)]

/-- An exact finite partition into the possibilities J, including zero
    residuals. Each part is bounded by the averaged weighted estimate. -/
theorem sum_partition_bound (p : I → J) (a : I → ℝ) (M : ℝ)
    (h : ∀ b, (∑ i, if p i = b then a i else 0) ≤ M) :
    ∑ i, a i ≤ (Fintype.card J : ℝ) * M := by
  calc
    _ = ∑ i, ∑ b : J, if p i = b then a i else 0 := by simp
    _ = ∑ b : J, ∑ i, if p i = b then a i else 0 := Finset.sum_comm
    _ ≤ ∑ _ : J, M := Finset.sum_le_sum (fun b _ => h b)
    _ = _ := by simp

/-- The manuscript's geometric factors, for a base C≥1, bounded by
    (24 C)^d K^(j/2), using only the elementary number of choices ≤2^d.
    The block-projection factor is absorbed separately. -/
theorem absorb_factors (d j : ℕ) (hjd : j ≤ d) (C K M : ℝ)
    (hC : 1 ≤ C) (hK : 0 < K) (hM : 0 ≤ M) :
    (2:ℝ)^d * ((3:ℝ)^j * C^(d-j) * (4*Real.sqrt K)^j * M) ≤
      (24*C)^d * K^((j:ℝ)/2) * M := by
  have hc : 0 ≤ C := by linarith
  have he : (Real.sqrt K)^j = K^((j:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK.le]
    congr 1
    ring
  rw [mul_pow, he]
  calc
    _ = (2:ℝ)^d * (12:ℝ)^j * C^(d-j) * K^((j:ℝ)/2) * M := by
      rw [show (12:ℝ) = 3*4 by norm_num, mul_pow]
      ring
    _ ≤ (2:ℝ)^d * (12:ℝ)^d * C^d * K^((j:ℝ)/2) * M := by
      gcongr
      · norm_num
      · exact hC
      · exact Nat.sub_le _ _
    _ = _ := by
      rw [show (24* C) = 2 * 12 * C by ring, mul_pow, mul_pow]

end QuditExponentAveraging
#print axioms QuditExponentAveraging.iterated_average
#print axioms QuditExponentAveraging.weighted_avg
#print axioms QuditExponentAveraging.sum_partition_bound
#print axioms QuditExponentAveraging.absorb_factors
