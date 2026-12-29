import Qudit_B_Local
import Qudit_V10_LocalHS
open QuditDilation QuditLocal QuditAmplification QuditLocalHS
namespace QuditComplex
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n m K : ℕ}
abbrev Space (K : ℕ) := Sum2 (Fin K) ℂ
abbrev Pad (n m K : ℕ) := (Idx n ⊕ Fin m) ≃ Fin K

def part (p : Pad n m K) (f : ℂ → ℝ) (x : Space K) : Big n :=
  fun j => f (x (p (.inl j)))

def output (p : Pad n m K) (A : Mat n) (x : Space K) : Space K :=
  (finiteLpEquiv (Fin K)).symm (fun k => Sum.elim
    (fun i => ∑ j, (A i j : ℂ) * x (p (.inl j))) (fun _ => 0) (p.symm k))

theorem out_left (p : Pad n m K) (A : Mat n) (x : Space K) (i : Idx n) :
    output p A x (p (.inl i)) = ∑ j, (A i j : ℂ) * x (p (.inl j)) := by
  unfold output
  change Sum.elim _ _ (p.symm (p (.inl i))) = _
  rw [p.symm_apply_apply]
  rfl

theorem out_right (p : Pad n m K) (A : Mat n) (x : Space K) (i : Fin m) :
    output p A x (p (.inr i)) = 0 := by
  unfold output
  change Sum.elim _ _ (p.symm (p (.inr i))) = _
  rw [p.symm_apply_apply]
  rfl

theorem decomp (p : Pad n m K) (x : Space K) :
    ‖x‖^2 = (‖part p Complex.re x‖^2 + ‖part p Complex.im x‖^2) +
      ∑ i : Fin m, ‖x (p (.inr i))‖^2 := by
  rw [norm_sq_tsum,tsum_fintype,← Equiv.sum_comp p (fun i => ‖x i‖^2),Fintype.sum_sum_type]
  congr 1
  simp only [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity : 0 ≤ ∑ i, ‖part p Complex.re x i‖^2),
    Real.sq_sqrt (by positivity : 0 ≤ ∑ i, ‖part p Complex.im x i‖^2)]
  simp only [part,Real.norm_eq_abs,sq_abs,← Finset.sum_add_distrib,Complex.sq_norm,
    Complex.normSq_apply]
  simp only [sq]

theorem output_bound (p : Pad n m K) (A : Mat n) (x : Space K) :
    ‖output p A x‖ ≤ ‖act A‖ * ‖x‖ := by
  have hr : part p Complex.re (output p A x) = act A (part p Complex.re x) := by
    ext i
    change (output p A x (p (.inl i))).re = ∑ j, A i j * (x (p (.inl j))).re
    rw [out_left]; simp
  have hi : part p Complex.im (output p A x) = act A (part p Complex.im x) := by
    ext i
    change (output p A x (p (.inl i))).im = ∑ j, A i j * (x (p (.inl j))).im
    rw [out_left]; simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [decomp p,hr,hi,mul_pow,decomp p x]
  simp only [out_right,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,add_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  rw [mul_add,← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((act A).le_opNorm _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) ((act A).le_opNorm _) 2)

def lin (p : Pad n m K) (A : Mat n) : Space K →ₗ[ℂ] Space K where
  toFun := output p A
  map_add' x y := by
    ext k
    obtain ⟨i,rfl⟩ := p.surjective k
    cases i <;> simp [out_left,out_right,lp.coeFn_add,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    ext k
    obtain ⟨i,rfl⟩ := p.surjective k
    cases i <;> simp [out_left,out_right,lp.coeFn_smul,Finset.mul_sum,mul_add,mul_left_comm]

def liftOp (p : Pad n m K) : Mat n →ₗ[ℝ] (Space K →L[ℂ] Space K) where
  toFun A := (lin p A).mkContinuous ‖act A‖ (output_bound p A)
  map_add' A B := by
    ext x k
    obtain ⟨i,rfl⟩ := p.surjective k
    change output p (A+B) x (p i) = output p A x (p i) + output p B x (p i)
    cases i <;> simp [out_left,out_right,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    ext x k
    obtain ⟨i,rfl⟩ := p.surjective k
    change output p (c • A) x (p i) = c • output p A x (p i)
    cases i <;> simp [out_left,out_right,Complex.real_smul,Finset.mul_sum,mul_assoc]

theorem lift_bound (p : Pad n m K) (A : Mat n) : ‖liftOp p A‖ ≤ ‖act A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (output_bound p A)

theorem choosePad (hK : 2 ≤ K) :
    ∃ n m : ℕ, 0 < n ∧ m ≤ 1 ∧ K ≤ 3*n ∧ Nonempty (Pad n m K) := by
  refine ⟨K/2,K%2,by omega,by omega,by omega,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Idx,Fintype.card_sum,Fintype.card_fin]
  omega
open QuditLemma61
open scoped InnerProductSpace InnerProduct
def padded (A : Mat n) (i j : Idx n ⊕ Fin m) : ℂ :=
  match i,j with
  | .inl a,.inl b => A a b
  | _,_ => 0

theorem entry (p : Pad n m K) (A : Mat n) (i j : Idx n ⊕ Fin m) :
    liftOp p A (e (p j)) (p i) = padded A i j := by
  change output p A (e (p j)) (p i) = _
  cases i with
  | inr a => rw [out_right]; cases j <;> rfl
  | inl a =>
    rw [out_left]
    cases j <;> simp only [e,lp.single_apply,Pi.single_apply,padded,p.injective.eq_iff,Sum.inl.injEq,reduceCtorEq,if_false,mul_zero,Finset.sum_const_zero,mul_ite,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem hermitian (p : Pad n m K) (A : Mat n) (hs : A.transpose = A) :
    (liftOp p A)† = liftOp p A := by
  apply clm_ext_e
  intro i
  ext j
  rw [← inner_e,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,inner_e]
  obtain ⟨a,rfl⟩ := p.surjective i
  obtain ⟨b,rfl⟩ := p.surjective j
  rw [entry,entry]
  have ht (i j) : A j i = A i j := congrArg (fun B : Mat n => B i j) hs
  cases a <;> cases b <;> simp [padded,ht]

theorem traceless (p : Pad n m K) (A : Mat n) (ht : A.trace = 0) :
    normalizedTrace (liftOp p A) = 0 := by
  unfold normalizedTrace
  simp_rw [col_eq_e]
  rw [← Equiv.sum_comp p (fun i => liftOp p A (e i) i),Fintype.sum_sum_type]
  simp only [entry,padded,Finset.sum_const_zero,add_zero,← Complex.ofReal_sum]
  change _ * (A.trace : ℂ) = _
  rw [ht,Complex.ofReal_zero,mul_zero]

#print axioms lift_bound
#print axioms choosePad
#print axioms hermitian
#print axioms traceless

theorem local_bound (p : Pad n m K) {q : ℕ} (H : Fin q → Mat n)
    (hb : ∀ t : Fin q → ℝ, ‖∑ i, t i • act (H i)‖ ≤ 64 * Real.sqrt (∑ i, t i^2))
    (t : Fin q → ℝ) :
    ‖∑ i, t i • liftOp p (H i)‖ ≤ 64 * Real.sqrt (∑ i, t i^2) := by
  have h := lift_bound p (∑ i, t i • H i)
  simp only [map_sum,map_smul] at h
  exact h.trans (hb t)

theorem all_dimensions (hK : 2 ≤ K) :
    ∃ n m q : ℕ, 0 < n ∧ m ≤ 1 ∧ (∃ r : ℕ, q = 2^r) ∧ q ≤ K ∧ K ≤ 12288*q ∧
    ∃ (p : Pad n m K) (H : Fin q → Mat n),
      Orthonormal ℝ (fun i => pack (H i)) ∧
      (∀ i, (liftOp p (H i))† = liftOp p (H i) ∧ normalizedTrace (liftOp p (H i)) = 0) ∧
      ∀ t : Fin q → ℝ, ‖∑ i, t i • liftOp p (H i)‖ ≤ 64 * Real.sqrt (∑ i, t i^2) := by
  obtain ⟨n,m,hn,hm,hk,⟨p⟩⟩ := choosePad hK
  obtain ⟨q,hq,hu,hc,H,ho,hs,hb⟩ := real_family hn
  have he := Fintype.card_congr p
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at he
  refine ⟨n,m,q,hn,hm,hq,by omega,by omega,p,H,ho,?_,local_bound p H hb⟩
  exact fun i => ⟨hermitian p _ (hs i).1,traceless p _ (hs i).2⟩

#print axioms all_dimensions
end
end QuditComplex
