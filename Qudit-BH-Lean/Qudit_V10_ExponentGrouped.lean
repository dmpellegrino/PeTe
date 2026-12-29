import Qudit_V10_ExponentDeduction
import Qudit_V10_ExponentCoefficient
import Qudit_V10_ExponentLimsup
open scoped BigOperators
open Classical Filter
noncomputable section
namespace QuditExponentGrouped
open QuditExponentSelection QuditExponentDeduction
variable {ν A : Type*} [Fintype ν] [Nonempty ν] [Fintype A] {d : ℕ}

/-- Full numerical conclusion for a grouped coefficient array
    with its weighted residual bounds supplied. The expression a_S is
    intrinsically defined as its Euclidean norm. -/
theorem grouped_bound (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K) (B : ℝ) (hB : 0 ≤ B)
    (hcard : Fintype.card A = (K^2-1)^d)
    (b : Supports ν d → A → ℝ) (hb : ∀ s t, 0 ≤ b s t)
    (hW : ∀ j : Fin d, ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports ν (d-j) => R.val)
        (residual (fun S => Real.sqrt (∑ a, b S a ^ 2)) j) ≤
        B * (K:ℝ) ^ ((j.val : ℝ)/2)) :
    (∑ s, ∑ a, b s a ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ))) ≤
      B * (K:ℝ) ^ (((d:ℝ)+3)/4) := by
  let a : Supports ν d → ℝ := fun S => Real.sqrt (∑ t, b S t ^ 2)
  have hk2 : 4 ≤ K^2 := by
    calc 4 = 2^2 := by norm_num
         _ ≤ K^2 := Nat.pow_le_pow_left hK 2
  have hq : 0 < K^2-1 := by omega
  have hK' : (2:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hks : 1 ≤ K^2 := by omega
  have hcoeff := QuditExponentCoefficient.coefficient_compare d (K^2-1) hd hq hcard b hb
  rw [Nat.cast_sub hks, Nat.cast_pow, Nat.cast_one] at hcoeff
  exact coefficient_final hd a (fun S => Real.sqrt_nonneg _) B (K:ℝ) _
    hB hK' hW hcoeff

/-- Uniform family of normalized arrays; conclusion at the limsup.
    Only the residual weighted bounds are hypotheses beyond the finite
    data and normalization. Each b_d contains precisely the absolute
    values of support-grouped coefficients (padded with zeros if needed).
    Taking B=C^d absorbs all fixed geometric factors. -/
theorem grouped_beta_bound (K : ℕ) (hK : 2 ≤ K) (C : ℝ) (hC : 0 ≤ C)
    (V : ℕ → Type*) (E : ℕ → Type*)
    [∀ d, Fintype (V d)] [∀ d, Nonempty (V d)] [∀ d, Fintype (E d)]
    (hcard : ∀ d, Fintype.card (E d) = (K^2-1)^d)
    (b : ∀ d, Supports (V d) d → E d → ℝ) (hb : ∀ d s t, 0 ≤ b d s t)
    (hW : ∀ d (j : Fin d), ((d-j.val : ℕ) : ℝ) *
      QuditWeights.W (fun R : Supports (V d) (d-j) => R.val)
        (residual (fun S => Real.sqrt (∑ a, b d S a ^ 2)) j) ≤
        C^d * (K:ℝ) ^ ((j.val : ℝ)/2)) :
    limsup (fun d : ℕ =>
      ((∑ s, ∑ a, b d s a ^ (2*(d:ℝ)/((d:ℝ)+1))) ^
        (((d:ℝ)+1)/(2*(d:ℝ)))) ^ (1/(d:ℝ))) atTop ≤ C * (K:ℝ)^(1/4:ℝ) := by
  have hKR : (0:ℝ) < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  apply QuditExponentLimsup.beta_bound C (K:ℝ) hC hKR
  · intro d
    exact Real.rpow_nonneg (Finset.sum_nonneg (fun s _ =>
      Finset.sum_nonneg (fun a _ => Real.rpow_nonneg (hb d s a) _))) _
  · intro d hd
    exact grouped_bound hd K hK (C^d) (pow_nonneg hC _) (hcard d) (b d) (hb d) (hW d)

end QuditExponentGrouped
#print axioms QuditExponentGrouped.grouped_bound
#print axioms QuditExponentGrouped.grouped_beta_bound
