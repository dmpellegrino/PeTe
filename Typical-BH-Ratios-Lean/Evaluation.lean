import Moments
import RadialLaw
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Moments Radial Torus
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {n : ℕ} (Λ : Finset (Fin n → ℕ))

def evaluation (Λ : Finset (Fin n → ℕ)) (z : T n) (a : Coeff Λ) :=
  √(2/(Λ.card:ℝ)) * (poly Λ (coeffs a) z).re

def phaseVec (z : T n) : Coeff Λ :=
  WithLp.toLp 2 (fun i : ↥Λ => conj (∏ j, (z j : ℂ)^i.val j))

def evalVec (z : T n) : Coeff Λ := √(2/(Λ.card:ℝ)) • phaseVec Λ z

lemma coeffReal (a b : Coeff Λ) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ => real_inner_eq_re_inner ℂ (a i) (b i))

lemma eval_inner (z : T n) (a : Coeff Λ) :
    evaluation Λ z a = ⟪evalVec Λ z, a⟫_ℝ := by
  rw [evalVec, real_inner_smul_left, coeffReal Λ, PiLp.inner_apply]
  simp [evaluation, poly, coeffs, phaseVec, RCLike.inner_apply]

lemma eval_gram (z w : T n) :
    ⟪evalVec Λ z, evalVec Λ w⟫_ℝ / 2 = (Q Λ (z / w)).re / Λ.card := by
  have eq : ⟪phaseVec Λ z, phaseVec Λ w⟫_ℂ = Q Λ (z / w) := by
    rw [PiLp.inner_apply, Q]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phaseVec, WithLp.ofLp_toLp, RCLike.inner_apply, starRingEnd_self_apply,
      Pi.div_apply, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, mul_pow,
      Finset.prod_mul_distrib, map_prod, map_pow]
    ring
  rw [evalVec, evalVec, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← sq, sq_sqrt (by positivity), coeffReal Λ, eq]
  change 2 / (Λ.card:ℝ) * (Q Λ (z / w)).re / 2 = _
  ring

lemma eval_joint {M : ℕ} (z : Fin M → T n)
    (h : HasGaussianLaw id (gaussian (Coeff Λ))) :
    HasGaussianLaw (fun a i => evaluation Λ (z i) a) (gaussian (Coeff Λ)) := by
  simp_rw [eval_inner]
  exact h.map (ContinuousLinearMap.pi (fun i => innerSL ℝ (evalVec Λ (z i))))

lemma normalChernoff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} (h : ν.map X = gaussianReal 0 1)
    (t : ℝ) (ht : 0 < t) : ν.real {w | X w ≤ -t} ≤ exp (-(t^2)/2) := by
  have hp : 0 < mgf X ν (-t) := by rw [mgf_gaussianReal h]; positivity
  refine (measure_le_le_exp_mul_mgf (-t) (neg_nonpos.mpr ht.le) (mgf_pos_iff.mp hp)).trans_eq ?_
  rw [mgf_gaussianReal h, ← exp_add, NNReal.coe_one]
  congr 1
  ring
#print axioms eval_inner
#print axioms eval_gram
#print axioms eval_joint
#print axioms normalChernoff
end
end TypicalBH

