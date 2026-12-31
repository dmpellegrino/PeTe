import CyclicBH_V10

namespace CyclicBH
open Finset

/-- Finite Minkowski inequality for a sum of nonnegative vectors. -/
theorem finiteMinkowski {X Y : Type*} [Fintype X] (s : Finset Y)
    (r : ℝ) (hr : 1 ≤ r) (f : Y → X → ℝ) (hf : ∀ y x, 0 ≤ f y x) :
    (∑ x, (∑ y ∈ s, f y x)^r)^(1/r) ≤
      ∑ y ∈ s, (∑ x, (f y x)^r)^(1/r) := by
  classical
  have hr' : 0 < r := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hr'.ne', Real.zero_rpow (inv_ne_zero hr'.ne')]
  | insert y s hy ih =>
    simp only [sum_insert hy]
    exact (Real.Lp_add_le_of_nonneg univ hr (fun _ _ => hf y _)
      (fun x _ => sum_nonneg fun z _ => hf z x)).trans (add_le_add le_rfl ih)

/-- Unnormalized finite-kernel Lp-to-L2 bound, restricted to nonnegative input. -/
def FiniteKernelHC {X : Type*} [Fintype X] (K : X → X → ℝ) (p C : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ y, 0 ≤ g y) →
    (∑ x, (∑ y, K x y * g y)^2) ≤ C * (∑ y, (g y)^p)^(2/p)

/-- Tensorization for independent positive finite kernels, with the exact
product of the one-dimensional constants and no cardinality loss. -/
theorem finiteKernelHC_tensor {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → X → ℝ) (J : Y → Y → ℝ) (p C D : ℝ)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : ∀ x y, 0 ≤ K x y)
    (_hJ : ∀ x y, 0 ≤ J x y)
    (hKC : FiniteKernelHC K p C) (hJD : FiniteKernelHC J p D) :
    FiniteKernelHC (fun x y : X × Y => K x.1 y.1 * J x.2 y.2) p (C*D) := by
  intro g hg
  let H (x : X) (y : Y) := ∑ u, K x u * g (u,y)
  let r := 2/p
  have hp' : 0 < p := by linarith
  have hr : 1 ≤ r := by unfold r; rw [le_div_iff₀ hp']; linarith
  have hr' : 0 < r := by linarith
  have hH (x y) : 0 ≤ H x y := sum_nonneg fun u _ => mul_nonneg (hK x u) (hg (u,y))
  have hstep (x : X) (y : Y) :
      ∑ z : X × Y, (K x z.1 * J y z.2) * g z = ∑ v, J y v * H x v := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro v _
    unfold H
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  have hpow (y : Y) :
      (∑ x, ((H x y)^p) ^ r)^(1/r) = (∑ x, (H x y)^2)^(1/r) := by
    congr 1
    apply sum_congr rfl
    intro x _
    rw [← Real.rpow_mul (hH x y)]
    have he : p*r = (2:ℝ) := by unfold r; field_simp
    rw [he, Real.rpow_two]
  have hm := finiteMinkowski (univ : Finset Y) r hr
    (fun y x => (H x y)^p) (fun y x => Real.rpow_nonneg (hH x y) _)
  simp_rw [hpow] at hm
  have hinner (v : Y) :
      (∑ x, (H x v)^2)^(1/r) ≤ C^(1/r) * (∑ u, (g (u,v))^p) := by
    have hs := hKC (fun u => g (u,v)) (fun u => hg (u,v))
    change (∑ x, (H x v)^2) ≤ C * (∑ u, (g (u,v))^p)^r at hs
    have hn : 0 ≤ ∑ u, (g (u,v))^p := sum_nonneg fun u _ => Real.rpow_nonneg (hg (u,v)) _
    have hh := Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hs
      (by positivity : 0 ≤ 1/r)
    rw [Real.mul_rpow hC (Real.rpow_nonneg hn _), one_div, Real.rpow_rpow_inv hn hr'.ne'] at hh
    simpa only [one_div] using hh
  have hbound :
      (∑ x, (∑ y, (H x y)^p)^r)^(1/r) ≤
        C^(1/r) * (∑ z : X × Y, (g z)^p) := by
    refine hm.trans ?_
    calc
      _ ≤ ∑ y, C^(1/r) * (∑ u, (g (u,y))^p) :=
        sum_le_sum fun y _ => hinner y
      _ = _ := by rw [← mul_sum, sum_comm, Fintype.sum_prod_type]
  have hB : 0 ≤ ∑ x, (∑ y, (H x y)^p)^r :=
    sum_nonneg fun x _ => Real.rpow_nonneg (sum_nonneg fun y _ => Real.rpow_nonneg (hH x y) _) _
  have hsumg : 0 ≤ ∑ z : X × Y, (g z)^p := sum_nonneg fun z _ => Real.rpow_nonneg (hg z) _
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hbound hr'.le
  rw [← Real.rpow_mul hB, one_div, inv_mul_cancel₀ hr'.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hC _) hsumg, ← Real.rpow_mul hC,
    inv_mul_cancel₀ hr'.ne', Real.rpow_one] at hb
  rw [Fintype.sum_prod_type]
  simp_rw [hstep]
  calc
    _ ≤ ∑ x, D * (∑ y, (H x y)^p)^r :=
      sum_le_sum fun x _ => hJD (H x) (hH x)
    _ = D * (∑ x, (∑ y, (H x y)^p)^r) := by rw [mul_sum]
    _ ≤ D * (C * (∑ z : X × Y, (g z)^p)^r) := mul_le_mul_of_nonneg_left hb hD
    _ = _ := by unfold r; ring

/-- Relabelling the input and output preserves a finite-kernel norm bound. -/
theorem finiteKernelHC_congr {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (K : Y → Y → ℝ) (p C : ℝ)
    (h : FiniteKernelHC K p C) :
    FiniteKernelHC (fun x y => K (e x) (e y)) p C := by
  intro g hg
  let f (y : Y) := g (e.symm y)
  have hh := h f (fun y => hg _)
  have he : (∑ x : X, (∑ y : X, K (e x) (e y) * g y)^2) =
      ∑ x : Y, (∑ y : Y, K x y * f y)^2 := by
    apply Fintype.sum_equiv e
    intro x
    congr 1
    apply Fintype.sum_equiv e
    intro y
    simp [f]
  have he' : (∑ y : X, (g y)^p) = ∑ y : Y, (f y)^p := by
    apply Fintype.sum_equiv e
    intro y
    simp [f]
  change (∑ x : X, (∑ y : X, K (e x) (e y) * g y)^2) ≤ _
  rw [he, he']
  exact hh

def finHeadTailEquiv (A : Type*) (n : ℕ) : (Fin (n+1) → A) ≃ A × (Fin n → A) :=
  { toFun := fun x => (x 0, Fin.tail x)
    invFun := fun x => Fin.cons x.1 x.2
    left_inv := fun x => Fin.cons_self_tail x
    right_inv := fun x => by simp }

lemma pottsProd_headTail (q : ℕ) [NeZero q] (n : ℕ) (ρ : ℝ)
    (x y : Fin (n+1) → ZMod q) :
    pottsProd q ρ x y =
      pottsKernel q ρ (finHeadTailEquiv _ n x).1 (finHeadTailEquiv _ n y).1 *
        pottsProd q ρ (finHeadTailEquiv _ n x).2 (finHeadTailEquiv _ n y).2 := by
  simp only [pottsProd, Fin.prod_univ_succ, finHeadTailEquiv, Equiv.coe_fn_mk, Fin.tail]

/-- A probability-normalized Potts estimate is equivalent to the finite
unnormalized estimate with constant N^(1-2/p). -/
theorem pottsHC_iff_finite (q n : ℕ) [NeZero q] (p ρ : ℝ) :
    RealPottsHC q n p ρ ↔ FiniteKernelHC (pottsProd q (n := n) ρ) p
      ((Fintype.card (Fin n → ZMod q) : ℝ)^(1-2/p)) := by
  let N : ℝ := Fintype.card (Fin n → ZMod q)
  have hN : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Fin n → ZMod q))
  have he (S : ℝ) (hS : 0 ≤ S) :
      N * (S/N)^(2/p) = N^(1-2/p) * S^(2/p) := by
    rw [Real.div_rpow hS hN.le, Real.rpow_sub hN, Real.rpow_one]
    ring
  unfold RealPottsHC FiniteKernelHC
  constructor <;> intro h g hg <;> have H := h g hg <;>
    have Hnonneg : 0 ≤ ∑ y, (g y)^p := sum_nonneg fun y _ => Real.rpow_nonneg (hg y) _
  · rw [← he _ Hnonneg]
    exact H
  · rw [he _ Hnonneg]
    exact H

/-- Exact tensorization for the Potts cube: a one-site hypercontractive
bound implies the same probability-normalized bound in every dimension. -/
theorem pottsHC_tensorize (q : ℕ) [NeZero q] (p ρ : ℝ)
    (hp : 1 ≤ p) (hp2 : p ≤ 2) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : FiniteKernelHC (pottsKernel q ρ) p ((q : ℝ)^(1-2/p))) :
    ∀ n : ℕ, RealPottsHC q n p ρ := by
  intro n
  rw [pottsHC_iff_finite]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  let C := (q : ℝ)^(1-2/p)
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hC : 0 ≤ C := Real.rpow_nonneg hq.le _
  have he (k : ℕ) : ((q:ℝ)^k)^(1-2/p) = C^k := by
    unfold C
    rw [← Real.rpow_natCast_mul hq.le, mul_comm, Real.rpow_mul_natCast hq.le]
  rw [he]
  induction n with
  | zero =>
    intro g hg
    have hp' : 0 < p := by linarith
    simp only [pow_zero, Finset.univ_unique, sum_singleton, pottsProd, univ_eq_empty,
      prod_empty, one_mul]
    have haux (x : Fin 0 → ZMod q) : (g x)^2 ≤ ((g x)^p)^(2/p) := by
      rw [← Real.rpow_mul (hg x), show p * (2/p) = (2:ℝ) by field_simp, Real.rpow_two]
    exact haux _
  | succ n ih =>
    have H := finiteKernelHC_tensor (pottsKernel q ρ) (pottsProd q ρ : (Fin n → ZMod q) → _)
      p C (C^n) hp hp2 hC (pow_nonneg hC _) (pottsKernel_nonneg q hρ hρ1)
      (pottsProd_nonneg q hρ hρ1) h ih
    have H' := finiteKernelHC_congr (finHeadTailEquiv (ZMod q) n) _ p (C*C^n) H
    have he : (fun x y => pottsKernel q ρ (finHeadTailEquiv (ZMod q) n x).1
          (finHeadTailEquiv (ZMod q) n y).1 *
        pottsProd q ρ (finHeadTailEquiv (ZMod q) n x).2
          (finHeadTailEquiv (ZMod q) n y).2) = pottsProd q ρ := by
      funext x y
      exact (pottsProd_headTail q n ρ x y).symm
    change FiniteKernelHC (fun x y => pottsKernel q ρ
      (finHeadTailEquiv (ZMod q) n x).1 (finHeadTailEquiv (ZMod q) n y).1 *
      pottsProd q ρ (finHeadTailEquiv (ZMod q) n x).2
      (finHeadTailEquiv (ZMod q) n y).2) p (C*C^n) at H'
    rw [he, ← pow_succ'] at H'
    exact H'

end CyclicBH

#print axioms CyclicBH.finiteMinkowski
#print axioms CyclicBH.finiteKernelHC_tensor

#print axioms CyclicBH.finiteKernelHC_congr
#print axioms CyclicBH.pottsProd_headTail
#print axioms CyclicBH.pottsHC_iff_finite
#print axioms CyclicBH.pottsHC_tensorize
