import LSReductionV12
import GrossV12

namespace CyclicBH
open Finset Set

theorem uniformMean_scale (q : ℕ) [NeZero q] (t : ℝ) (f : ZMod q → ℝ) :
    uniformMean q (fun z => t*f z) = t*uniformMean q f := by
  unfold uniformMean
  rw [← mul_sum]
  ring

theorem uniformEntropy_scale (q : ℕ) [NeZero q] (t : ℝ) (ht : 0 < t)
    (f : ZMod q → ℝ) :
    uniformEntropy q (fun z => t*f z) = t*uniformEntropy q f := by
  have hlog (x : ℝ) : (t*x)*Real.log (t*x) = t*(x*Real.log x) + (t*Real.log t)*x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_mul ht.ne' hx]
      ring
  unfold uniformEntropy
  simp_rw [hlog]
  have H : uniformMean q (fun x => t*(f x*Real.log (f x)) + (t*Real.log t)*f x) =
      t*uniformMean q (fun x => f x*Real.log (f x)) +
      (t*Real.log t)*uniformMean q f := by
    unfold uniformMean
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  rw [H, uniformMean_scale, hlog]
  ring

theorem uniformVariance_scale (q : ℕ) [NeZero q] (t : ℝ) (f : ZMod q → ℝ) :
    uniformVariance q (fun z => t*f z) = t^2*uniformVariance q f := by
  unfold uniformVariance
  simp_rw [mul_pow]
  rw [uniformMean_scale, uniformMean_scale]
  ring

theorem lsSphere_entVar (q : ℕ) [NeZero q] (C : ℝ) (f : ZMod q → ℝ)
    (hf : lsSphereConstraint f = 1) :
    (q:ℝ)*(uniformEntropy q (fun x => (f x)^2)-C*uniformVariance q f) =
      lsSphereObjective (C/q) f + Real.log q - C := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hs : ∑ z, (f z)^2 = 1 := hf
  unfold uniformEntropy uniformVariance uniformMean lsSphereObjective
  rw [hs, Real.log_div one_ne_zero hq, Real.log_one]
  field_simp
  ring

/-- The sharp LSI on a uniform finite space follows from the inequality
for all nonnegative two-valued functions on the same space. -/
theorem uniformLSI_of_twoValueReduction (q : ℕ) [NeZero q] (C : ℝ) (hC : 0 ≤ C)
    (hTwo : ∀ (f : ZMod q → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∀ i, f i = a ∨ f i = b) →
      uniformEntropy q (fun x => (f x)^2) ≤ C*uniformVariance q f) :
    ∀ f : ZMod q → ℝ, uniformEntropy q (fun x => (f x)^2) ≤ C*uniformVariance q f := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨g,a,b,hg,ha,hb,htwo,hm⟩ := lsSphere_two_values (ι := ZMod q) (C/q)
    (div_nonneg hC hq.le)
  have hgs : lsSphereObjective (C/q) g + Real.log q - C ≤ 0 := by
    rw [← lsSphere_entVar q C g hg]
    exact mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr (hTwo g a b ha hb htwo))
  have hSphere (f : ZMod q → ℝ) (hf : lsSphereConstraint f = 1) :
      uniformEntropy q (fun x => (f x)^2) ≤ C*uniformVariance q f := by
    have hobj := hm (show f ∈ {g | lsSphereConstraint g = 1} from hf)
    change lsSphereObjective (C/q) f ≤ lsSphereObjective (C/q) g at hobj
    have h : (q:ℝ)*(uniformEntropy q (fun x => (f x)^2)-C*uniformVariance q f) ≤ 0 := by
      rw [lsSphere_entVar q C f hf]
      linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h hq)
  intro f
  by_cases hzero : ∀ z, f z = 0
  · simp [uniformEntropy, uniformVariance, uniformMean, hzero]
  let S := Real.sqrt (lsSphereConstraint f)
  have hS2 : S^2 = lsSphereConstraint f := Real.sq_sqrt (sum_nonneg (fun z _ => sq_nonneg _))
  have hS : 0 < S := by
    apply Real.sqrt_pos.2
    push Not at hzero
    obtain ⟨i,hi⟩ := hzero
    exact (sq_pos_of_ne_zero hi).trans_le
      (single_le_sum (fun z _ => sq_nonneg (f z)) (mem_univ i))
  let k : ZMod q → ℝ := fun x => f x/S
  have hk : lsSphereConstraint k = 1 := by
    unfold lsSphereConstraint k
    simp_rw [div_pow, ← sum_div]
    rw [hS2]
    change lsSphereConstraint f / lsSphereConstraint f = 1
    rw [← hS2, div_self (pow_ne_zero 2 hS.ne')]
  have he : f = fun z => S*k z := by
    funext z
    dsimp [k]
    field_simp
  have h := hSphere k hk
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  simp_rw [mul_pow]
  rw [uniformEntropy_scale q (S^2) (sq_pos_of_pos hS), uniformVariance_scale q S k]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg S)]

end CyclicBH
#print axioms CyclicBH.uniformMean_scale
#print axioms CyclicBH.uniformEntropy_scale
#print axioms CyclicBH.uniformVariance_scale
#print axioms CyclicBH.lsSphere_entVar
#print axioms CyclicBH.uniformLSI_of_twoValueReduction
