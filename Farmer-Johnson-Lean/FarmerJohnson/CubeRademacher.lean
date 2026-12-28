import FarmerJohnson.CubeInvariant

/-! Scalar test for translation-invariant families and the numerical
central-binomial inequality in the proof of the sharp Khintchine bound. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.CubeInvariant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (b : Bool) : ℝ := if b then 1 else -1

def signTest (v : Cube ι) : ℝ := (1/2)*∑ i, sign (v i)

omit [DecidableEq ι] in
theorem signTest_contraction (v w : Cube ι) :
    |signTest v-signTest w| ≤ hammingDist v w := by
  unfold signTest hammingDist
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), ← Finset.sum_sub_distrib]
  calc
    _ ≤ (1/2)*∑ i, |sign (v i)-sign (w i)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      cases hv : v i <;> cases hw : w i <;> norm_num [sign, hv, hw]

theorem signTest_flip_difference (v : Cube ι) (s : Finset ι) :
    signTest v-signTest (flip s v) = ∑ i ∈ s, sign (v i) := by
  unfold signTest
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ = ∑ i, if i ∈ s then sign (v i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hs : i ∈ s <;> cases hv : v i <;> norm_num [flip, sign, hs, hv]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- The even Rademacher first-moment closed form appearing in the
manuscript. This lemma records the numerical bound independently of
the counting argument relating it to the mean of the sign sums. -/
def centralMean (m : ℕ) : ℝ :=
  2*(m:ℝ)*((2*m).choose m : ℝ)/(4:ℝ)^m

theorem centralMean_pos (m : ℕ) (hm : 0 < m) : 0 < centralMean m := by
  unfold centralMean
  have hchoose : 0 < (2*m).choose m := Nat.choose_pos (by omega)
  positivity

theorem centralChoose_step (m : ℕ) :
    ((2*(m+1)).choose (m+1) : ℝ)*(m+1) =
      2*(2*(m:ℝ)+1)*((2*m).choose m : ℝ) := by
  have h := Nat.choose_mul_succ_eq (2*m) m
  have hsub : 2*m+1-m=m+1 := by omega
  rw [hsub] at h
  have hsym : (2*m+1).choose (m+1) = (2*m+1).choose m := by
    rw [← hsub]
    exact Nat.choose_symm (by omega)
  have hrec : (2*(m+1)).choose (m+1) =
      2*((2*m+1).choose m) := by
    rw [show 2*(m+1) = 2*m+1+1 by omega, Nat.choose_succ_succ, hsym]
    omega
  have h' : ((2*m).choose m : ℝ)*(2*(m:ℝ)+1) =
      ((2*m+1).choose m : ℝ)*(m+1) := by exact_mod_cast h
  rw [hrec]
  push_cast
  nlinarith

theorem centralMean_step (m : ℕ) (hm : 0 < m) :
    centralMean (m+1) = ((2*(m:ℝ)+1)/(2*(m:ℝ)))*centralMean m := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := centralChoose_step m
  unfold centralMean
  push_cast
  rw [pow_succ]
  calc
    _ = (2*(((2*(m+1)).choose (m+1):ℝ)*((m:ℝ)+1)))/((4:ℝ)^m*4) := by ring
    _ = _ := by
      rw [h]
      field_simp [hmR]
      ring

/-- Sharp numerical lower bound for the central-binomial expression. -/
theorem centralMean_sq_ge (m : ℕ) (hm : 0 < m) :
    (m:ℝ) ≤ (centralMean m)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m=0
    · subst m
      norm_num [centralMean]
    · have hm' : 0 < m := by omega
      have hmr : 0 < (m:ℝ) := by exact_mod_cast hm'
      have hbase := ih hm'
      rw [centralMean_step m hm', mul_pow, Nat.cast_succ]
      have hratio : ((2*(m:ℝ)+1)/(2*(m:ℝ)))^2 * (m:ℝ) ≥ (m:ℝ)+1 := by
        rw [div_pow]
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity : 0 < (2*(m:ℝ))^2)).mpr
        nlinarith
      exact hratio.trans (mul_le_mul_of_nonneg_left hbase (sq_nonneg _))

end FarmerJohnson.CubeInvariant
end

#print axioms FarmerJohnson.CubeInvariant.signTest_contraction
#print axioms FarmerJohnson.CubeInvariant.signTest_flip_difference
#print axioms FarmerJohnson.CubeInvariant.centralChoose_step
#print axioms FarmerJohnson.CubeInvariant.centralMean_step
#print axioms FarmerJohnson.CubeInvariant.centralMean_sq_ge
