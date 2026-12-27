import LPChunks.PartialColoringFoundations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace PTColoring

universe uPath

/-- The finite path space is a product of the successive sign alphabets. -/

def lmPath (B : Type uPath) : ℕ → Type uPath
  | 0 => PUnit
  | n+1 => B × lmPath B n

noncomputable instance lmPathFintype (B : Type*) [Fintype B] (n : ℕ) :
    Fintype (lmPath B n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    change Fintype (B × lmPath B n)
    letI := ih
    infer_instance

/-- The probability of a path is the product of its one-step probabilities. -/
noncomputable def lmPathWeight {B : Type*} (w : B → ℝ) :
    (n : ℕ) → lmPath B n → ℝ
  | 0, _ => 1
  | n+1, p => w p.1 * lmPathWeight w n p.2

/-- Deterministic evaluation of the terminal state on an actual path. -/
def lmPathEnd {X B : Type*} (next : X → B → X) :
    (n : ℕ) → X → lmPath B n → X
  | 0, x, _ => x
  | n+1, x, p => lmPathEnd next n (next x p.1) p.2

theorem lm_path_weight_nonneg {B : Type*} (w : B → ℝ)
    (hw : ∀ b, 0 ≤ w b) (n : ℕ) (p : lmPath B n) :
    0 ≤ lmPathWeight w n p := by
  induction n with
  | zero => simp [lmPathWeight]
  | succ n ih =>
    exact mul_nonneg (hw p.1) (ih p.2)

/-- The recursive expectation agrees with the explicit weighted sum
over all terminal paths, simultaneously for every test function. -/
theorem lm_path_average_eq {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ)
    (n : ℕ) (x : X) :
    lmWalkAverage w next f n x =
      ∑ p : lmPath B n, lmPathWeight w n p * f (lmPathEnd next n x p) := by
  classical
  induction n generalizing x with
  | zero => simp [lmWalkAverage, lmPath, lmPathWeight, lmPathEnd, lmPathFintype]
  | succ n ih =>
    rw [lmWalkAverage]
    simp only [ih, Finset.mul_sum]
    change (∑ b : B, ∑ p : lmPath B n,
      w b*(lmPathWeight w n p*f (lmPathEnd next n (next x b) p))) =
      ∑ p : B × lmPath B n,
        (w p.1*lmPathWeight w n p.2)*f (lmPathEnd next n (next x p.1) p.2)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc]

theorem lm_walk_constant {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (hs : (∑ b, w b) = 1)
    (c : ℝ) (n : ℕ) (x : X) :
    lmWalkAverage w next (fun _ => c) n x = c := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [lmWalkAverage]
    simp only [ih, ← Finset.sum_mul, hs, one_mul]

theorem lm_path_weight_total {B : Type*} [Fintype B]
    (w : B → ℝ) (hs : (∑ b, w b) = 1) (n : ℕ) :
    (∑ p : lmPath B n, lmPathWeight w n p) = 1 := by
  have h := lm_path_average_eq w (fun (_ : Unit) (_ : B) => ())
    (fun _ => (1 : ℝ)) n ()
  rw [lm_walk_constant w _ hs] at h
  simpa only [mul_one] using h.symm

/-- The sharp scalar Rademacher estimate is already in Mathlib 4.19. -/
theorem lm_cosh_subgaussian (x : ℝ) :
    Real.cosh x ≤ Real.exp (x^2/2) :=
  Real.cosh_le_exp_half_sq x

#print axioms lm_path_weight_nonneg
#print axioms lm_path_average_eq
#print axioms lm_walk_constant
#print axioms lm_path_weight_total
#print axioms lm_cosh_subgaussian

/-- Fair signs on a finite alphabet. -/
noncomputable def lmSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def lmSignAverage (a : ℕ → ℝ) (f : ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => (lmSignAverage a f n (x+a n)+
      lmSignAverage a f n (x-a n))/2

theorem lm_sign_mean (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    lmSignAverage a (fun y => y) n x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [lmSignAverage, ih, ih]
    ring

theorem lm_sign_second_moment (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    lmSignAverage a (fun y => y^2) n x =
      x^2+∑ k ∈ Finset.range n, (a k)^2 := by
  induction n generalizing x with
  | zero => simp [lmSignAverage]
  | succ n ih =>
    rw [lmSignAverage, ih, ih, Finset.sum_range_succ]
    ring

/-- The product of the scalar Rademacher MGFs is obtained by an
exact finite induction, without independent-function infrastructure. -/
theorem lm_sign_mgf_exact (a : ℕ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) :
    lmSignAverage a (fun y => Real.exp (t*y)) n x =
      Real.exp (t*x)*(∏ k ∈ Finset.range n, Real.cosh (t*a k)) := by
  induction n generalizing x with
  | zero => simp [lmSignAverage]
  | succ n ih =>
    rw [lmSignAverage, ih, ih, Finset.prod_range_succ, Real.cosh_eq]
    rw [show t*(x+a n) = t*x+t*a n by ring,
      show t*(x-a n) = t*x+(-(t*a n)) by ring,
      Real.exp_add, Real.exp_add]
    ring

/-- Finite scalar Rademacher sums satisfy the variance-sensitive
subgaussian bound. -/
theorem lm_sign_mgf_bound (a : ℕ → ℝ) (t : ℝ) (n : ℕ) (x : ℝ) :
    lmSignAverage a (fun y => Real.exp (t*y)) n x ≤
      Real.exp (t*x+(t^2/2)*(∑ k ∈ Finset.range n, (a k)^2)) := by
  induction n generalizing x with
  | zero => simp [lmSignAverage]
  | succ n ih =>
    rw [lmSignAverage, Finset.sum_range_succ]
    let A : ℝ := (t^2/2)*(∑ k ∈ Finset.range n, (a k)^2)
    have hp := ih (x+a n)
    have hm := ih (x-a n)
    change lmSignAverage a (fun y => Real.exp (t*y)) n (x+a n) ≤
      Real.exp (t*(x+a n)+A) at hp
    change lmSignAverage a (fun y => Real.exp (t*y)) n (x-a n) ≤
      Real.exp (t*(x-a n)+A) at hm
    calc
      _ ≤ (Real.exp (t*(x+a n)+A)+Real.exp (t*(x-a n)+A))/2 :=
        div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num)
      _ = Real.exp (t*x+A)*Real.cosh (t*a n) := by
        have hp' : Real.exp (t*(x+a n)+A) = Real.exp (t*x+A)*Real.exp (t*a n) := by
          rw [show t*(x+a n)+A = (t*x+A)+t*a n by ring,Real.exp_add]
        have hm' : Real.exp (t*(x-a n)+A) = Real.exp (t*x+A)*Real.exp (-(t*a n)) := by
          rw [show t*(x-a n)+A = (t*x+A)+(-(t*a n)) by ring,Real.exp_add]
        rw [hp',hm',Real.cosh_eq]
        ring
      _ ≤ Real.exp (t*x+A)*Real.exp ((t*a n)^2/2) :=
        mul_le_mul_of_nonneg_left (lm_cosh_subgaussian _) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        dsimp [A]
        congr 1; ring

/-- Bessel's inequality controls the scalar variance in any
orthonormal family of available directions. -/
theorem lm_direction_variance {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (b : I → E) (hb : Orthonormal ℝ b) (v : E) :
    (∑ i, (@inner ℝ E _ (b i) v)^2) ≤ ‖v‖^2 := by
  have h := hb.sum_inner_products_le (s := Finset.univ) v
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- Choosing signs in an orthonormal basis of the free space gives
exact energy equal to its dimension, even before taking expectation. -/
theorem lm_orthonormal_sign_energy {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (b : I → E) (hb : Orthonormal ℝ b) (s : I → ℝ)
    (hs : ∀ i, (s i)^2 = 1) :
    ‖∑ i, s i • b i‖^2 = (Fintype.card I : ℝ) := by
  have hinner : @inner ℝ E _ (∑ i, s i • b i) (∑ i, s i • b i) =
      ∑ i, (s i)^2 := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, hb.inner_right_fintype s i, pow_two]
  have hnorm : @inner ℝ E _ (∑ i, s i • b i) (∑ i, s i • b i) =
      ‖∑ i, s i • b i‖^2 := real_inner_self_eq_norm_sq _
  rw [← hnorm, hinner]
  simp [hs]

/-- A direction in the orthogonal complement of the frozen normals
has zero increment along every frozen normal. -/
theorem lm_frozen_normal_zero {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype I]
    (b : I → E) (v : E) (s : I → ℝ)
    (hb : ∀ i, @inner ℝ E _ (b i) v = 0) :
    @inner ℝ E _ (∑ i, s i • b i) v = 0 := by
  rw [sum_inner]
  simp only [real_inner_smul_left, hb, mul_zero, Finset.sum_const_zero]

#print axioms lm_sign_mean
#print axioms lm_sign_second_moment
#print axioms lm_sign_mgf_exact
#print axioms lm_sign_mgf_bound
#print axioms lm_direction_variance
#print axioms lm_orthonormal_sign_energy
#print axioms lm_frozen_normal_zero

end PTColoring

