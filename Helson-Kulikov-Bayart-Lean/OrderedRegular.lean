import JointLoss
noncomputable section
namespace Helson
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ordered_regular {a c : H →L[ℝ] H} {A : E →L[ℝ] H} {b ρ d : ℝ}
    (hc : CutPair a c A) (sa : ∀ x y, ⟪a x,y⟫ = ⟪x,a y⟫)
    (sc : ∀ x y, ⟪c x,y⟫ = ⟪x,c y⟫)
    (hb : 0 ≤ b) (hr : 0 ≤ ρ) (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2)
    (hd : d = 0 ∨ d = 1) :
    OrderedStep (regOp a c A b ρ d) (a + d • c) := by
  let P := regOp a c A b ρ d
  let B := a + d • c
  have h := reg_bounds hc hb hr hA hd
  have e (x y : H) : ⟪x,P y⟫ = ⟪x,a y⟫ +
      d * ((b+ρ)⁻¹ * ⟪A.adjoint (c x),A.adjoint (c y)⟫) := by
    change ⟪x,a y + d • A ((b+ρ)⁻¹ • A.adjoint (c y))⟫ = _
    rw [inner_add_right,real_inner_smul_right,hc.restrict,← adjoint_inner_left A,real_inner_smul_right]
  have se (x y : H) : ⟪P x,y⟫ = ⟪x,P y⟫ := by
    rw [real_inner_comm y (P x),e,e,real_inner_comm (a x) y,sa,
      real_inner_comm (A.adjoint (c x)) (A.adjoint (c y))]
  have sb (x y : H) : ⟪B x,y⟫ = ⟪x,B y⟫ := by
    change ⟪a x+d • c x,y⟫ = ⟪x,a y+d • c y⟫
    rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,sa,sc]
  have f (x : H) : ‖B x‖^2 ≤ ⟪x,B x⟫ := by
    change ‖a x + d • c x‖^2 ≤ ⟪x,a x+d • c x⟫
    rcases hd with h0|h1
    · rw [h0,zero_smul,add_zero,hc.left]
    · rw [h1,one_smul,norm_add_sq_real,hc.disjoint,inner_add_right,hc.left,hc.right]
      linarith
  refine ⟨⟨⟨se,?_⟩,fun x => (h x).1⟩,⟨⟨sb,?_⟩,f⟩,?_⟩
  · intro x
    exact le_of_sq_le_sq ((h x).1.trans ((h x).2.1.trans (h x).2.2)) (norm_nonneg _)
  · intro x
    exact le_of_sq_le_sq ((f x).trans (h x).2.2) (norm_nonneg _)
  · intro x
    rw [sub_apply,inner_sub_right]
    exact sub_nonneg.mpr (h x).2.1

theorem cut_symmetric {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    (hs : MeasurableSet S) (x y : Lp ℂ 2 μ) :
    ⟪cutMap hs x,y⟫ = ⟪x,cutMap hs y⟫ := by
  rw [real_inner_comm y (cutMap hs x),cut_inner hs y x,cut_inner hs x y,real_inner_comm]

theorem coordinate_order {n : ℕ} {p ρ d : ℝ} (hp : 1 < p) (j : Fin (n+1))
    {S T : Set ℂ} (hs : MeasurableSet S) (ht : MeasurableSet T) (hd : Disjoint S T)
    (B : Lp ℂ 2 (bergman p)) (hr : 0 ≤ ρ) (hd' : d = 0 ∨ d = 1) :
    let a := coordCut (p := p) j hs
    let c := coordCut (p := p) j ht
    let e := cutMap ht B
    OrderedStep (regOp a c (coordSlice hp j e) (‖e‖^2) ρ d) (a+d • c) := by
  intro a c e
  letI := bergman_probability hp
  have h : CutPair a c (coordSlice hp j e) := by
    apply indicator_pair _ _ (hd.preimage (fun y : Fin (n+1) → ℂ => y j))
    intro v
    exact (coord_restrict hp j ht (cutMap ht B) v).trans (by rw [cut_twice])
  exact ordered_regular h (cut_symmetric _) (cut_symmetric _) (sq_nonneg _) hr
    (coord_sq hp j e) hd'

#print axioms coordinate_order
end Helson
