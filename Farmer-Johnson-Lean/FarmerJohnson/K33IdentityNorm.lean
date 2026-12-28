import FarmerJohnson.ZZZK33OrdinarySup
import FarmerJohnson.ZZZZZZK33TrianglePublished
namespace FarmerJohnson.K33
open K33Lift
theorem vertexDenominator (p : ℝ) (k : ℕ) (u v : Fin k → Vertex) (w : Fin k → ℝ) :
    Summing.ordinaryDenominator u v w p =
      listOrdinaryDenominator (fun i => (u i).idx) (fun i => (v i).idx) w p := by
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

theorem identity_admissible (p C : ℝ) :
    Summing.Admissible (id : Vertex → Vertex) p C ↔ OriginalAdmissible p C := by
  constructor
  · intro h k u v w hw
    have H := h k (fun i => Vertex.mk (u i)) (fun i => Vertex.mk (v i)) w hw
    change Real.rpow (listNumerator u v w p) (1/p) ≤ C * Summing.ordinaryDenominator (fun i => Vertex.mk (u i)) (fun i => Vertex.mk (v i)) w p at H
    rw [vertexDenominator] at H
    exact H
  · intro h k u v w hw
    change Real.rpow (Summing.poweredNumerator id u v w p) (1/p) ≤ C * Summing.ordinaryDenominator u v w p
    rw [vertexDenominator]
    exact h k (fun i => (u i).idx) (fun i => (v i).idx) w hw

theorem identity_norm (p : ℝ) (hp : 1 ≤ p) :
    Summing.piLExtended (id : Vertex → Vertex) p = ENNReal.ofReal (Real.rpow 3 (1/p)) := by
  have h := original_isLeast p hp
  apply le_antisymm
  · exact Summing.piLExtended_le_of_admissible _ p (Real.rpow 3 (1/p)) (Real.rpow_nonneg (by norm_num) _)
      ((identity_admissible p _).2 h.1)
  · apply le_sInf
    rintro _ ⟨C,rfl⟩
    exact ENNReal.ofReal_le_ofReal (h.2 ((identity_admissible p _).1 C.property.2))
end FarmerJohnson.K33
#print axioms FarmerJohnson.K33.vertexDenominator
#print axioms FarmerJohnson.K33.identity_admissible
#print axioms FarmerJohnson.K33.identity_norm
