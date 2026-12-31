import RosWeightedTailIntegrate
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

def moment (p : ℝ) (W : X → ℝ) : ℝ :=
  (∑ x, (W x)^p)/(Fintype.card X:ℝ)

theorem scalar_tail_split (p H t e w : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hw : 0 ≤ w) (hle : t ≤ e+w) :
    (if 2*H < t then t^p else 0) ≤
      (2:ℝ)^p*(e^p + if H < w then w^p else 0) := by
  by_cases h : 2*H < t
  · rw [if_pos h]
    by_cases he' : t ≤ 2*e
    · have h1 := Real.rpow_le_rpow ht he' hp
      rw [Real.mul_rpow (by norm_num) he] at h1
      have hh : 0 ≤ (if H < w then w^p else 0) := by
        split
        · exact Real.rpow_nonneg hw _
        · exact le_rfl
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (Real.rpow_nonneg (by norm_num) _))
    · have hw' : t ≤ 2*w := by linarith
      have hh : H < w := by linarith
      rw [if_pos hh]
      have h1 := Real.rpow_le_rpow ht hw' hp
      rw [Real.mul_rpow (by norm_num) hw] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg he p)) (Real.rpow_nonneg (by norm_num) _))
  · rw [if_neg h]
    apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    apply add_nonneg (Real.rpow_nonneg he _)
    split
    · exact Real.rpow_nonneg hw _
    · exact le_rfl

theorem tail_split (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (T E W : X → ℝ) (hT : ∀ x, 0 ≤ T x) (hE : ∀ x, 0 ≤ E x)
    (hW : ∀ x, 0 ≤ W x) (hle : ∀ x, T x ≤ E x+W x) :
    tailMoment p (2*H) T ≤ (2:ℝ)^p*(moment p E + tailMoment p H W) := by
  unfold tailMoment moment
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    scalar_tail_split p H (T x) (E x) (W x) hp hH (hT x) (hE x) (hW x) (hle x)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib]
  ring

theorem uniform_tail_from_count (p gamma D P C : ℝ) (hp : 0 < p) (hpg : 1 < p*gamma)
    (hD : 0 < D) (T E : X → ℝ) (hT : ∀ x, 0 ≤ T x) (hE : ∀ x, 0 ≤ E x)
    (hEbound : moment p E ≤ C*P)
    (m N : ℕ) (hm : m ≤ N)
    (hmax : ∀ x, max (T x-E x) 0 ≤ D*((2:ℝ)^N)^(1-gamma))
    (hcount : ∀ a ∈ Ico m N, (((univ.filter fun x : X =>
      D*((2:ℝ)^a)^(1-gamma) < max (T x-E x) 0).card:ℝ) /
      Fintype.card X) ≤ ((2:ℝ)^a)^(1-p)) :
    tailMoment p (2*(D*((2:ℝ)^m)^(1-gamma))) T ≤
      (2:ℝ)^p*(C*P+dyadicTailConstant p gamma D*((2:ℝ)^m)^(1-p*gamma)) := by
  let W := fun x => max (T x-E x) 0
  have hW : ∀ x, 0 ≤ W x := fun x => le_max_right _ _
  have hTW : ∀ x, T x ≤ E x+W x := fun x => by
    have h := le_max_left (T x-E x) 0
    dsimp [W]; linarith
  have h1 := tail_split p (D*((2:ℝ)^m)^(1-gamma)) hp.le (by positivity)
    T E W hT hE hW hTW
  have h2 := dyadic_tail_integration p gamma D hp hpg hD W hW m N hm hmax hcount
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hEbound h2) (by positivity))

#print axioms uniform_tail_from_count
end
end RosWeighted
