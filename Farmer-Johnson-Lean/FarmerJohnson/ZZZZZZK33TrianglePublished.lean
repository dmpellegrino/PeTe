import FarmerJohnson.ZZZZZK33TriangleOrdinaryGap
import FarmerJohnson.GeneralSummingProperties
import Mathlib.Analysis.InnerProductSpace.Convex

/-! The exact triangle norm and strict Hilbert-testing gap in the
general (unrooted numerator, genuinely rooted scalar supremum) definition
of the Lipschitz summing constant. -/

open scoped BigOperators
namespace FarmerJohnson.K33
open K33Lift
noncomputable section

private theorem rpow_half (x : ℝ) : Real.rpow x (1/2) = Real.sqrt x :=
  (Real.sqrt_eq_rpow x).symm
private theorem rpow_two (x : ℝ) : Real.rpow x 2 = x^2 := Real.rpow_two x

def triangleVertexMap (x : Vertex) : EuclideanSpace ℝ (Fin 4) := triangleMap x.idx

theorem triangleVertexMap_lipschitz : LipschitzWith 1 triangleVertexMap :=
  triangleMap_lipschitz

theorem triangleGeneralDenominator_eq (k : ℕ) (u v : Fin k → Vertex) (w : Fin k → ℝ) :
    Summing.ordinaryDenominator u v w 2 =
      listOrdinaryDenominator (fun i => (u i).idx) (fun i => (v i).idx) w 2 := by
  unfold Summing.ordinaryDenominator listOrdinaryDenominator
  congr 1
  apply Set.ext
  intro r
  constructor
  · rintro ⟨g,rfl⟩
    let f : Fin 6 → ℝ := fun i => g.val (Vertex.mk i)
    have hf : ScalarContraction f := (scalarContraction_iff_lipschitz f).2 (by
      change LipschitzWith 1 (fun x : Vertex => g.val (Vertex.mk x.idx))
      exact g.property)
    exact ⟨⟨f,hf⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨fun x => g.val x.idx,(scalarContraction_iff_lipschitz g.val).1 g.property⟩,rfl⟩

theorem triangleGeneralNumerator_eq (k : ℕ) (u v : Fin k → Vertex) (w : Fin k → ℝ) :
    Real.rpow (Summing.poweredNumerator triangleVertexMap u v w 2) (1/2) =
      Real.sqrt (triangleListNumerator (fun i => (u i).idx) (fun i => (v i).idx) w) := by
  rw [rpow_half]
  congr 1
  simp only [Summing.poweredNumerator, triangleListNumerator, triangleVertexMap, rpow_two]

theorem triangleGeneralAdmissible_iff (C : ℝ) :
    Summing.Admissible triangleVertexMap 2 C ↔ TriangleListOrdinaryAdmissible C := by
  constructor
  · intro h k u v w hw
    have H := h k (fun i => Vertex.mk (u i)) (fun i => Vertex.mk (v i)) w hw
    change Real.rpow (Summing.poweredNumerator triangleVertexMap _ _ w 2) (1/2) ≤
      C * Summing.ordinaryDenominator _ _ w 2 at H
    rw [triangleGeneralNumerator_eq, triangleGeneralDenominator_eq] at H
    exact H
  · intro h k u v w hw
    change Real.rpow (Summing.poweredNumerator triangleVertexMap u v w 2) (1/2) ≤
      C * Summing.ordinaryDenominator u v w 2
    rw [triangleGeneralNumerator_eq, triangleGeneralDenominator_eq]
    exact h k (fun i => (u i).idx) (fun i => (v i).idx) w hw

theorem triangle_piL_eq : Summing.piL triangleVertexMap 2 = Real.sqrt (9/8) := by
  have hl : IsLeast {C : ℝ | 0 ≤ C ∧ Summing.Admissible triangleVertexMap 2 C}
      (Real.sqrt (9/8)) := by
    refine ⟨⟨Real.sqrt_nonneg _, (triangleGeneralAdmissible_iff _).2
      triangleListOrdinary_isLeast.1⟩, ?_⟩
    intro C hC
    exact triangleListOrdinary_isLeast.2 ((triangleGeneralAdmissible_iff C).1 hC.2)
  exact hl.csInf_eq

theorem triangle_piL_manuscript : Summing.piL triangleVertexMap 2 = 3/(2*Real.sqrt 2) := by
  rw [triangle_piL_eq, ← triangleOrdinaryConstant_eq, triangleOrdinaryConstant_manuscript]

/-- A genuine finite-list ordinary rooted scalar test, valid on arbitrary
metric domains, no finiteness of the domain itself needed. -/
theorem triangle_precomp_admissible {α : Type*} [PseudoMetricSpace α]
    (S : α → Fin 6) (hS : Separated S) (ε : ℝ) (hε : 0 < ε) (hεmax : ε < 1/100)
    (hpack : NoThreeNear (α := α) ε) :
    Summing.Admissible (fun x => triangleMap (S x)) 2
      (Real.sqrt ((triangleGapConstant ε)⁻¹)) := by
  let c := triangleGapConstant ε
  have hc : 0 < c := by
    dsimp [c]
    linarith [triangleGapConstant_gt ε hε (small_epsilon_cross ε hεmax)]
  intro k u v w hw
  let N := Summing.poweredNumerator (fun x => triangleMap (S x)) u v w 2
  let D := Summing.ordinaryDenominator u v w 2
  let g : FamilyIndex → α → ℝ := fun ω => liftedTest S ε ω.1 ω.2
  have hLip (ω : FamilyIndex) : LipschitzWith 1 (g ω) :=
    liftedTest_lipschitz S hS ε hε.le (by linarith) ω.1 ω.2
  have hBdd : BddAbove (Summing.scalarValues u v w 2
      (fun r => Real.rpow r (1/2))) :=
    Summing.scalarValues_bddAbove u v w hw 2 (by norm_num) _
      (fun a b _ hab => by simp only [rpow_half]; exact Real.sqrt_le_sqrt hab)
  have hroot (ω : FamilyIndex) :
      Real.sqrt (Summing.poweredScalarSum u v w 2 (g ω)) ≤ D := by
    rw [← rpow_half]
    exact le_csSup hBdd ⟨⟨g ω,hLip ω⟩,rfl⟩
  have hD : 0 ≤ D := (Real.sqrt_nonneg _).trans (hroot (0, fun _ => false))
  have hscalar (ω : FamilyIndex) : Summing.poweredScalarSum u v w 2 (g ω) ≤ D^2 := by
    have H := (sq_le_sq₀ (Real.sqrt_nonneg _) hD).2 (hroot ω)
    rwa [Real.sq_sqrt (Summing.poweredScalarSum_nonneg u v w hw 2 (g ω))] at H
  have h : c*N ≤ D^2 := calc
    c*N = ∑ l : Fin k, w l * (c*Real.rpow (dist (triangleMap (S (u l)))
        (triangleMap (S (v l)))) 2) := by
      dsimp [N, Summing.poweredNumerator]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ ≤ ∑ l : Fin k, w l * ((Fintype.card FamilyIndex : ℝ)⁻¹ *
        ∑ ω : FamilyIndex, Real.rpow |g ω (u l)-g ω (v l)| 2) := by
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left
        (triangle_lifted_pointwise S hS ε hε hεmax hpack (u l) (v l)) (hw l)
    _ = (Fintype.card FamilyIndex : ℝ)⁻¹ *
        ∑ l : Fin k, ∑ ω : FamilyIndex, w l * Real.rpow |g ω (u l)-g ω (v l)| 2 := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro ω _
      ring
    _ = (Fintype.card FamilyIndex : ℝ)⁻¹ *
        ∑ ω : FamilyIndex, Summing.poweredScalarSum u v w 2 (g ω) := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ (Fintype.card FamilyIndex : ℝ)⁻¹ * ∑ _ω : FamilyIndex, D^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ω _ => hscalar ω)) (by positivity)
    _ = D^2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, family_card]
      ring
  have hp : N ≤ c⁻¹*D^2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h)
  have H := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_sq_eq_abs, abs_of_nonneg hD] at H
  change Real.rpow N (1/2) ≤ Real.sqrt c⁻¹ * D
  rw [rpow_half]
  exact H

/-- Every nonexpansive precomposition from a metric subset of a real
Hilbert space has a common strictly smaller ordinary summing norm.
The domain is permitted to be arbitrary, strengthening the finite test. -/
theorem triangle_Hilbert_strict_testing_gap (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    ∃ C : ℝ, 0 ≤ C ∧ C < Summing.piL triangleVertexMap 2 ∧
      ∀ (α : Type*) [PseudoMetricSpace α] (ι : α → V), Isometry ι →
      ∀ (S : α → Vertex), LipschitzWith 1 S →
        Summing.piL (triangleVertexMap ∘ S) 2 ≤ C := by
  obtain ⟨ε,hε,_,hεmax,hpack⟩ :=
    K33Packing.exists_closedBall_packing_gap_lt (V := V) (1/100 : ℝ) (by norm_num)
  let C : ℝ := Real.sqrt ((triangleGapConstant ε)⁻¹)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hlt : C < Real.sqrt (9/8) := by
    apply Real.sqrt_lt_sqrt
    · exact inv_nonneg.mpr (by linarith [triangleGapConstant_gt ε hε (small_epsilon_cross ε hεmax)])
    · rw [triangleGapConstant_inverse ε hε (small_epsilon_cross ε hεmax)]
      exact triangle_precomposition_constant_lt ε hε hεmax
  refine ⟨C,hC,by rwa [triangle_piL_eq],?_⟩
  intro α _ ι hι S hS
  have hsep : Separated (fun x => (S x).idx) := by
    intro x y
    simpa only [vertex_dist, NNReal.coe_one, one_mul] using hS.dist_le_mul x y
  have hA : Summing.Admissible (triangleVertexMap ∘ S) 2 C :=
    triangle_precomp_admissible (fun x => (S x).idx) hsep ε hε hεmax
      (noThreeNear_of_isometry ι hι ε hpack)
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨hC,hA⟩

end
end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.triangleVertexMap_lipschitz
#print axioms FarmerJohnson.K33.triangleGeneralDenominator_eq
#print axioms FarmerJohnson.K33.triangleGeneralNumerator_eq
#print axioms FarmerJohnson.K33.triangleGeneralAdmissible_iff
#print axioms FarmerJohnson.K33.triangle_piL_eq
#print axioms FarmerJohnson.K33.triangle_piL_manuscript
#print axioms FarmerJohnson.K33.triangle_precomp_admissible
#print axioms FarmerJohnson.K33.triangle_Hilbert_strict_testing_gap
