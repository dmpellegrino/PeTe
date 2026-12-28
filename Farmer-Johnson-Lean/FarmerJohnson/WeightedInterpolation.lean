import FarmerJohnson.CubeInvariant
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Abel

/-! Multilinear extension from a weighted Hamming cube to the unit
box, written recursively as affine combinations. The edge estimates
give a global bound for the weighted Manhattan distance. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.WeightedInterpolation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev Vertices (n : ℕ) := Fin n → Bool
abbrev Box (n : ℕ) := Fin n → ℝ

def vertexCoord (b : Bool) : ℝ := if b then 1 else 0

def inUnitBox {n : ℕ} (t : Box n) : Prop := ∀ i, 0 ≤ t i ∧ t i ≤ 1

def edgeBound {n : ℕ} (w : Fin n → ℝ) (A : Vertices n → H) : Prop :=
  ∀ j v u, (∀ i, i ≠ j → v i = u i) → ‖A v-A u‖ ≤ w j

def interpolant : (n : ℕ) → (Vertices n → H) → Box n → H
  | 0,A,_ => A (fun i => Fin.elim0 i)
  | n+1,A,t =>
    (1-t 0) • interpolant n (fun v => A (Fin.cons false v)) (Fin.tail t) +
      t 0 • interpolant n (fun v => A (Fin.cons true v)) (Fin.tail t)

/-- It agrees with the vertex assignment on every binary vertex. -/
theorem interpolant_vertex : ∀ (n : ℕ) (A : Vertices n → H) (v : Vertices n),
    interpolant n A (fun i => vertexCoord (v i)) = A v := by
  intro n
  induction n with
  | zero =>
    intro A v
    change A (fun i => Fin.elim0 i) = A v
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro A v
    rw [interpolant]
    change (1-vertexCoord (v 0)) • interpolant n (fun w => A (Fin.cons false w))
      (fun i => vertexCoord ((Fin.tail v) i)) +
      vertexCoord (v 0) • interpolant n (fun w => A (Fin.cons true w))
      (fun i => vertexCoord ((Fin.tail v) i)) = A v
    rw [ih _ (Fin.tail v), ih _ (Fin.tail v)]
    cases hv : v 0
    · simp only [hv, vertexCoord, Bool.false_eq_true, if_false, sub_zero, one_smul, zero_smul, add_zero]
      rw [← hv, Fin.cons_self_tail]
    · simp only [hv, vertexCoord, if_true, sub_self, zero_smul, one_smul, zero_add]
      rw [← hv, Fin.cons_self_tail]

/-- The norm of the difference of affine combinations with the same
parameter is controlled by the common bound on their endpoints. -/
theorem affine_same_parameter (x₀ x₁ y₀ y₁ : H) (t C : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : ‖x₀-y₀‖ ≤ C) (h₁ : ‖x₁-y₁‖ ≤ C) :
    ‖((1-t) • x₀+t • x₁)-((1-t) • y₀+t • y₁)‖ ≤ C := by
  rw [show ((1-t) • x₀+t • x₁)-((1-t) • y₀+t • y₁) =
    (1-t) • (x₀-y₀)+t • (x₁-y₁) by rw [smul_sub,smul_sub]; abel]
  calc
    _ ≤ ‖(1-t) • (x₀-y₀)‖+‖t • (x₁-y₁)‖ := norm_add_le _ _
    _ = (1-t)*‖x₀-y₀‖+t*‖x₁-y₁‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht₁),abs_of_nonneg ht₀]
    _ ≤ (1-t)*C+t*C := add_le_add
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left h₁ ht₀)
    _ = C := by ring

/-- Uniform endpoint differences continue to be bounded after interpolation. -/
theorem interpolant_uniform_difference : ∀ (n : ℕ) (A B : Vertices n → H)
    (t : Box n) (C : ℝ), inUnitBox t → (∀ v, ‖A v-B v‖ ≤ C) →
      ‖interpolant n A t-interpolant n B t‖ ≤ C := by
  intro n
  induction n with
  | zero =>
    intro A B t C ht h
    exact h _
  | succ n ih =>
    intro A B t C ht h
    rw [interpolant,interpolant]
    exact affine_same_parameter _ _ _ _ _ _ (ht 0).1 (ht 0).2
      (ih _ _ _ _ (fun i => ht i.succ) (fun v => h (Fin.cons false v)))
      (ih _ _ _ _ (fun i => ht i.succ) (fun v => h (Fin.cons true v)))

/-- Change of the affine parameter contributes at most the endpoint
distance times the parameter difference. -/
theorem affine_parameter_change (a b : H) (t s W : ℝ) (hW : ‖a-b‖ ≤ W) :
    ‖((1-t) • a+t • b)-((1-s) • a+s • b)‖ ≤ W*|t-s| := by
  rw [show ((1-t) • a+t • b)-((1-s) • a+s • b) =
      (t-s) • (b-a) by simp only [sub_smul,one_smul,smul_sub]; abel]
  rw [norm_smul,Real.norm_eq_abs,norm_sub_rev b a,mul_comm W]
  exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)

omit [NormedSpace ℝ H] in
/-- The edge hypothesis descends to either face with the first bit fixed. -/
theorem edgeBound_tail {n : ℕ} (w : Fin (n+1) → ℝ) (A : Vertices (n+1) → H)
    (h : edgeBound w A) (b : Bool) :
    edgeBound (Fin.tail w) (fun v => A (Fin.cons b v)) := by
  intro j u v huv
  apply h j.succ _ _
  intro i hi
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cons_succ]
    apply huv i
    intro he
    apply hi
    rw [he]

/-- The interpolant has the weighted Manhattan Lipschitz bound on the box. -/
theorem interpolant_weighted_bound : ∀ (n : ℕ) (w : Fin n → ℝ)
    (A : Vertices n → H) (t s : Box n), inUnitBox t → inUnitBox s →
    edgeBound w A →
    ‖interpolant n A t-interpolant n A s‖ ≤ ∑ i, w i*|t i-s i| := by
  intro n
  induction n with
  | zero => simp [interpolant]
  | succ n ih =>
    intro w A t s ht hs hA
    let A₀ : Vertices n → H := fun v => A (Fin.cons false v)
    let A₁ : Vertices n → H := fun v => A (Fin.cons true v)
    let C : ℝ := ∑ i : Fin n, w i.succ*|t i.succ-s i.succ|
    have h0 : ‖interpolant n A₀ (Fin.tail t)-interpolant n A₀ (Fin.tail s)‖ ≤ C :=
      ih _ _ _ _ (fun i => ht i.succ) (fun i => hs i.succ) (edgeBound_tail w A hA false)
    have h1 : ‖interpolant n A₁ (Fin.tail t)-interpolant n A₁ (Fin.tail s)‖ ≤ C :=
      ih _ _ _ _ (fun i => ht i.succ) (fun i => hs i.succ) (edgeBound_tail w A hA true)
    have hcross : ‖interpolant n A₀ (Fin.tail s)-interpolant n A₁ (Fin.tail s)‖ ≤ w 0 := by
      apply interpolant_uniform_difference n _ _ _ _ (fun i => hs i.succ)
      intro v
      apply hA 0 _ _
      intro i hi
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ i => simp [A₀,A₁]
    rw [Fin.sum_univ_succ, interpolant, interpolant]
    let T : H := (1-t 0) • interpolant n A₀ (Fin.tail s) +
      t 0 • interpolant n A₁ (Fin.tail s)
    have htstep : ‖((1-t 0) • interpolant n A₀ (Fin.tail t) +
        t 0 • interpolant n A₁ (Fin.tail t))-T‖ ≤ C :=
      affine_same_parameter _ _ _ _ _ _ (ht 0).1 (ht 0).2 h0 h1
    have hsstep : ‖T-((1-s 0) • interpolant n A₀ (Fin.tail s) +
        s 0 • interpolant n A₁ (Fin.tail s))‖ ≤ w 0*|t 0-s 0| :=
      affine_parameter_change _ _ _ _ _ hcross
    change ‖((1-t 0) • interpolant n A₀ (Fin.tail t) +
        t 0 • interpolant n A₁ (Fin.tail t))-
        ((1-s 0) • interpolant n A₀ (Fin.tail s) +
        s 0 • interpolant n A₁ (Fin.tail s))‖ ≤ w 0*|t 0-s 0|+C
    exact (norm_sub_le_norm_sub_add_norm_sub _ T _).trans
      (by linarith [add_le_add htstep hsstep])

/-- In-box interpolation stays in every convex set containing all the vertices. -/
theorem interpolant_mem_convex : ∀ (n : ℕ) (A : Vertices n → H) (t : Box n)
    (S : Set H), Convex ℝ S → (∀ v, A v ∈ S) → inUnitBox t → interpolant n A t ∈ S := by
  intro n
  induction n with
  | zero =>
    intro A t S hS hA ht
    exact hA _
  | succ n ih =>
    intro A t S hS hA ht
    rw [interpolant]
    exact hS (ih _ _ _ hS (fun v => hA (Fin.cons false v)) (fun i => ht i.succ))
      (ih _ _ _ hS (fun v => hA (Fin.cons true v)) (fun i => ht i.succ))
      (sub_nonneg.mpr (ht 0).2) (ht 0).1 (by ring)

theorem interpolant_mem_convexHull (n : ℕ) (A : Vertices n → H) (t : Box n)
    (ht : inUnitBox t) : interpolant n A t ∈ convexHull ℝ (Set.range A) :=
  interpolant_mem_convex _ _ _ _ (convex_convexHull ℝ _) (fun v => subset_convexHull ℝ _ ⟨v,rfl⟩) ht

end FarmerJohnson.WeightedInterpolation
end

#print axioms FarmerJohnson.WeightedInterpolation.interpolant_vertex
#print axioms FarmerJohnson.WeightedInterpolation.interpolant_uniform_difference
#print axioms FarmerJohnson.WeightedInterpolation.affine_parameter_change
#print axioms FarmerJohnson.WeightedInterpolation.edgeBound_tail
#print axioms FarmerJohnson.WeightedInterpolation.interpolant_weighted_bound
#print axioms FarmerJohnson.WeightedInterpolation.interpolant_mem_convexHull
