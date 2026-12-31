import RosWeightedSmallOriginal
import RosWeightedDyadicSums
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

def tailMoment (p H : ℝ) (W : X → ℝ) : ℝ :=
  (∑ x, if H < W x then (W x)^p else 0)/(Fintype.card X:ℝ)

theorem scalar_tail_shells (p : ℝ) (hp : 0 ≤ p) (t : ℕ → ℝ)
    (ht : ∀ a, 0 ≤ t a) (w : ℝ) (hw : 0 ≤ w)
    (m N : ℕ) (hm : m ≤ N) (hmax : w ≤ t N) :
    (if t m < w then w^p else 0) ≤
      ∑ a ∈ Ico m N, if t a < w then (t (a+1))^p else 0 := by
  induction N, hm using Nat.le_induction with
  | base => simp [not_lt.mpr hmax]
  | succ N hm ih =>
    rw [sum_Ico_succ_top hm]
    by_cases hh : w ≤ t N
    · simpa [not_lt.mpr hh] using ih hh
    · have h1 := Real.rpow_le_rpow hw hmax hp
      have h2 : 0 ≤ ∑ a ∈ Ico m N, if t a < w then (t (a+1))^p else 0 := by
        apply sum_nonneg
        intro a ha
        split
        · exact Real.rpow_nonneg (ht (a+1)) p
        · exact le_rfl
      simp only [if_pos (lt_of_not_ge hh)]
      split <;> linarith [Real.rpow_nonneg (ht (N+1)) p]

theorem finite_tail_shells (p : ℝ) (hp : 0 ≤ p) (t : ℕ → ℝ) (ht : ∀ a, 0 ≤ t a)
    (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (m N : ℕ) (hm : m ≤ N) (hmax : ∀ x, W x ≤ t N) :
    tailMoment p (t m) W ≤ ∑ a ∈ Ico m N,
      (t (a+1))^p * (((univ.filter (fun x : X => t a < W x)).card:ℝ)/(Fintype.card X:ℝ)) := by
  classical
  unfold tailMoment
  refine (div_le_div_of_nonneg_right (sum_le_sum fun x _ =>
    scalar_tail_shells p hp t ht (W x) (hW x) m N hm (hmax x)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem dyadic_exponent_tail (e : ℝ) (he : e < 0) (m N : ℕ) :
    ∑ a ∈ Ico m N, ((2:ℝ)^a)^e ≤ ((2:ℝ)^m)^e/(1-(2:ℝ)^e) := by
  rw [sum_Ico_eq_sum_range]
  have hq : 0 ≤ (2:ℝ)^e := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2:ℝ)^e < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hp (a : ℕ) : ((2:ℝ)^(m+a))^e = ((2:ℝ)^m)^e*((2:ℝ)^e)^a := by
    rw [pow_add,Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (a:ℝ),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  simp_rw [hp,← mul_sum]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (geom_sum_uniform hq hq1 (N-m))
    (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^m) e)

def dyadicTailConstant (p gamma D : ℝ) : ℝ :=
  D^p*(2:ℝ)^(p*(1-gamma))/(1-(2:ℝ)^(1-p*gamma))

theorem dyadic_tail_integration (p gamma D : ℝ) (hp : 0 < p) (hpg : 1 < p*gamma)
    (hD : 0 < D) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (m N : ℕ) (hm : m ≤ N)
    (hmax : ∀ x, W x ≤ D*((2:ℝ)^N)^(1-gamma))
    (hcount : ∀ a ∈ Ico m N, (((univ.filter fun x : X => D*((2:ℝ)^a)^(1-gamma) < W x).card:ℝ) /
      Fintype.card X) ≤ ((2:ℝ)^a)^(1-p)) :
    tailMoment p (D*((2:ℝ)^m)^(1-gamma)) W ≤
      dyadicTailConstant p gamma D*((2:ℝ)^m)^(1-p*gamma) := by
  let t := fun a : ℕ => D*((2:ℝ)^a)^(1-gamma)
  have ht : ∀ a, 0 ≤ t a := fun a => by dsimp [t]; positivity
  have hshell := finite_tail_shells p hp.le t ht W hW m N hm hmax
  refine hshell.trans ?_
  calc
    _ ≤ ∑ a ∈ Ico m N, (t (a+1))^p * ((2:ℝ)^a)^(1-p) :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hcount a ha) (Real.rpow_nonneg (ht _) _)
    _ = (D^p*(2:ℝ)^(p*(1-gamma)))*(∑ a ∈ Ico m N, ((2:ℝ)^a)^(1-p*gamma)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      dsimp [t]
      rw [Real.mul_rpow hD.le (by positivity),← Real.rpow_mul (by positivity),
        pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0:ℝ)≤2)]
      have he : (1-gamma)*p+(1-p) = 1-p*gamma := by ring
      rw [show (2:ℝ)^((1-gamma)*p) = (2:ℝ)^(p*(1-gamma)) by rw [mul_comm]]
      rw [show D^p*(((2:ℝ)^a)^((1-gamma)*p)*(2:ℝ)^(p*(1-gamma)))*((2:ℝ)^a)^(1-p) =
        (D^p*(2:ℝ)^(p*(1-gamma)))*(((2:ℝ)^a)^((1-gamma)*p)*((2:ℝ)^a)^(1-p)) by ring]
      rw [← Real.rpow_add (by positivity),he]
    _ ≤ _ := by
      have hh := dyadic_exponent_tail (1-p*gamma) (by linarith) m N
      unfold dyadicTailConstant
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left hh (show 0 ≤ D^p*(2:ℝ)^(p*(1-gamma)) by positivity)

#print axioms finite_tail_shells
#print axioms dyadic_tail_integration
end
end RosWeighted
