import AffinePower
import BoundaryWitness

noncomputable section
namespace Helson
open scoped ComplexConjugate
open Polynomial

variable {w z : ℂ} {a : ℝ}

theorem witness_linear (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (c : ℂ) (ha : 0 < a) :
    BoundaryWitness (fun u => ‖phi w (u*z) - c‖^a) := by
  let A := w-c
  let B := (1-c*conj w)*z
  have he (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖phi w (u*z) - c‖^a =
      ‖A+B*u‖^a * (‖1+conj w*(u*z)‖^a)⁻¹ := by
    have hd := phi_denom hw (show ‖u*z‖ ≤ 1 by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans hu)
    have hx : phi w (u*z) - c = (A+B*u)/(1+conj w*(u*z)) := by
      unfold phi A B
      field_simp
      ring
    rw [hx, norm_div, Real.div_rpow (norm_nonneg _) (norm_nonneg _), div_eq_mul_inv]
  have h : BoundaryWitness (fun u => ‖A+B*u‖^a) := by
    obtain ⟨F,df,hf,ef⟩ := affine_power A B ha
    exact ⟨F, df, by simpa using hf, ef⟩
  obtain ⟨G,dG,hG,eG⟩ := witness_mul h (witness_denom hw hz a) (by positivity)
  refine ⟨G, dG, ?_, fun u hu => (eG u hu).trans (he u hu.le).symm⟩
  exact (he 0 (by simp)).le.trans hG

theorem witness_poly (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (P : ℂ[X]) (ha : 0 < a) :
    BoundaryWitness (fun u => ‖P.eval (phi w (u*z))‖^a) := by
  have hmul (Q R : ℂ[X])
      (hQ : BoundaryWitness (fun u => ‖Q.eval (phi w (u*z))‖^a))
      (hR : BoundaryWitness (fun u => ‖R.eval (phi w (u*z))‖^a)) :
      BoundaryWitness (fun u => ‖(Q*R).eval (phi w (u*z))‖^a) := by
    simp_rw [eval_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact witness_mul hQ hR (by positivity)
  have hroots (s : Multiset ℂ) : BoundaryWitness (fun u =>
      ‖(s.map fun c => X - C c).prod.eval (phi w (u*z))‖^a) := by
    induction s using Multiset.induction_on with
    | empty => simpa using witness_const 1 zero_le_one
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      apply hmul _ _ _ ih
      simp_rw [eval_sub, eval_X, eval_C]
      exact witness_linear hw hz c ha
  rw [eq_prod_roots_of_splits_id (IsAlgClosed.splits P)]
  apply hmul _ _ _ (hroots P.roots)
  simp_rw [eval_C]
  exact witness_const _ (by positivity)

#print axioms witness_linear
#print axioms witness_poly
end Helson
