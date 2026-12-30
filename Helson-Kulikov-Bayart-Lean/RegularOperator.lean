import Regularized
noncomputable section
namespace Helson
open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def regBlock (A : E →L[ℝ] F) (b ρ : ℝ) : F →L[ℝ] F :=
  A.comp ((b+ρ)⁻¹ • A.adjoint)

theorem block_bounds (A : E →L[ℝ] F) {b ρ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ ρ)
    (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2) (G : F) :
    ‖regBlock A b ρ G‖^2 ≤ ⟪G,regBlock A b ρ G⟫ ∧
    ⟪G,regBlock A b ρ G⟫ ≤ ‖G‖^2 := by
  let ξ := regularCoeff A b ρ G
  change ‖A ξ‖^2 ≤ ⟪G,A ξ⟫ ∧ ⟪G,A ξ⟫ ≤ ‖G‖^2
  rcases (add_nonneg hb hr).eq_or_lt with h|h
  · have hz : ξ = 0 := by unfold ξ regularCoeff; rw [← h,inv_zero,zero_smul]
    simp [hz,sq_nonneg]
  have he : A.adjoint G = (b+ρ) • ξ := by
    unfold ξ regularCoeff
    rw [smul_inv_smul₀ h.ne']
  have hi : ⟪G,A ξ⟫ = (b+ρ)*‖ξ‖^2 := by
    rw [← adjoint_inner_left,he,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hx := sq_nonneg ‖G - A ξ‖
  rw [norm_sub_sq_real,hi,hA] at hx
  rw [hi,hA]
  constructor <;> nlinarith [mul_nonneg hr (sq_nonneg ‖ξ‖)]

structure CutPair (a c : F →L[ℝ] F) (A : E →L[ℝ] F) : Prop where
  left : ∀ G, ⟪G,a G⟫ = ‖a G‖^2
  right : ∀ G, ⟪G,c G⟫ = ‖c G‖^2
  disjoint : ∀ G, ⟪a G,c G⟫ = 0
  support : ∀ x, c (A x) = A x
  cross : ∀ G x, ⟪a G,A x⟫ = 0
  restrict : ∀ G x, ⟪G,A x⟫ = ⟪c G,A x⟫

def regOp (a c : F →L[ℝ] F) (A : E →L[ℝ] F) (b ρ d : ℝ) :=
  a + d • ((regBlock A b ρ).comp c)

variable {a c : F →L[ℝ] F} {A : E →L[ℝ] F} {b ρ d : ℝ}

theorem reg_bounds (hc : CutPair a c A) (hb : 0 ≤ b) (hr : 0 ≤ ρ)
    (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2) (hd : d = 0 ∨ d = 1) (G : F) :
    let P := regOp a c A b ρ d
    ‖P G‖^2 ≤ ⟪G,P G⟫ ∧ ⟪G,P G⟫ ≤ ⟪G,(a+d • c) G⟫ ∧
    ⟪G,(a+d • c) G⟫ ≤ ‖G‖^2 := by
  intro P
  have ht := sq_nonneg ‖G - (a G + c G)‖
  rw [norm_sub_sq_real,inner_add_right,hc.left,hc.right,norm_add_sq_real,hc.disjoint] at ht
  change ‖a G + d • regBlock A b ρ (c G)‖^2 ≤ ⟪G,a G + d • regBlock A b ρ (c G)⟫ ∧
    ⟪G,a G + d • regBlock A b ρ (c G)⟫ ≤ ⟪G,a G + d • c G⟫ ∧
    ⟪G,a G + d • c G⟫ ≤ ‖G‖^2
  have h := block_bounds A hb hr hA (c G)
  have he : ⟪G,regBlock A b ρ (c G)⟫ = ⟪c G,regBlock A b ρ (c G)⟫ :=
    hc.restrict G (regularCoeff A b ρ (c G))
  have hz : ⟪a G,regBlock A b ρ (c G)⟫ = 0 := hc.cross G (regularCoeff A b ρ (c G))
  rcases hd with rfl|rfl
  · simp only [zero_smul,add_zero,hc.left]
    exact ⟨le_rfl,le_rfl,by linarith [sq_nonneg ‖c G‖]⟩
  · simp only [one_smul,norm_add_sq_real,inner_add_right,hc.left,hc.right,he,hz]
    exact ⟨by linarith [h.1],by linarith [h.2],by linarith⟩

theorem reg_loss (hc : CutPair a c A) (hb : 0 ≤ b)
    (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2) (hd : d = 0 ∨ d = 1)
    (G : F) (u : E) (hu : ‖u‖ ≤ 1) :
    let r := ‖c G-A u‖^2
    let P := regOp a c A b r d
    let ξ := regularCoeff A b r (c G)
    P G = a G + d • A ξ ∧
    0 ≤ ⟪G,(a+d • c) G - P G⟫ ∧ ⟪G,(a+d • c) G - P G⟫ ≤ 2*d*r ∧
    ‖ξ‖^2 ≤ 2 ∧ ‖(a+d • c) G - P G‖^2 ≤ 2*d*r := by
  intro r P ξ
  obtain ⟨hl,hu',hx⟩ := regular_error A hb hA (c G) u hu
  have hp : P G = a G + d • A ξ := rfl
  have he : (a+d • c) G - P G = d • (c G - A ξ) := by
    rw [hp,add_apply,smul_apply,add_sub_add_left_eq_sub,smul_sub]
  have hf : ‖A ξ‖^2 ≤ ⟪c G,A ξ⟫ := (block_bounds A hb (sq_nonneg ‖c G-A u‖) hA (c G)).1
  change ‖c G‖^2 - ⟪c G,A ξ⟫ ≤ 2*r at hu'
  rw [he,real_inner_smul_right,inner_sub_right,hc.right,hc.restrict G ξ]
  refine ⟨hp,?_,?_,hx,?_⟩
  · exact mul_nonneg (by rcases hd with h|h <;> rw [h] <;> norm_num) hl
  · rw [show 2*d*r = d*(2*r) by ring]
    exact mul_le_mul_of_nonneg_left hu' (by rcases hd with h|h <;> rw [h] <;> norm_num)
  · rcases hd with h|h
    · simp [h]
    · rw [h,one_smul,norm_sub_sq_real]
      linarith

#print axioms reg_bounds
#print axioms reg_loss
end Helson
