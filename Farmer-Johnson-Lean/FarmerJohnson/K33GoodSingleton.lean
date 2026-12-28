import FarmerJohnson.K33Definitions
import FarmerJohnson.K33Packing

/-! The forbidden three-point packing gives a missing close fiber on
the side opposite to any vertex of K₃,₃. Empty fibers are permitted:
the universal far-distance condition holds vacuously for them. -/

namespace FarmerJohnson.K33

variable {α : Type*} [PseudoMetricSpace α]

/-- A forbidden configuration of three mutually 2-separated points
in a closed ball of radius 1+ε. -/
def NoThreeNear (ε : ℝ) : Prop :=
  ∀ c x y z : α,
    x ∈ Metric.closedBall c (1+ε) → y ∈ Metric.closedBall c (1+ε) →
    z ∈ Metric.closedBall c (1+ε) →
    2 ≤ dist x y → 2 ≤ dist x z → 2 ≤ dist y z → False

theorem exists_far_of_triple (S : α → Fin 6)
    (hS : ∀ x y, (graphDist (S x) (S y) : ℝ) ≤ dist x y)
    (ε : ℝ) (hpack : NoThreeNear (α := α) ε)
    (x : α) (a b c : Fin 6)
    (hab : graphDist a b = 2) (hac : graphDist a c = 2)
    (hbc : graphDist b c = 2) :
    (∀ y, S y = a → 1+ε ≤ dist x y) ∨
    (∀ y, S y = b → 1+ε ≤ dist x y) ∨
    (∀ y, S y = c → 1+ε ≤ dist x y) := by
  classical
  by_contra! h
  obtain ⟨⟨u, hu, hdu⟩, ⟨⟨v, hv, hdv⟩, ⟨w, hw, hdw⟩⟩⟩ := h
  apply hpack x u v w
  · rw [Metric.mem_closedBall, dist_comm]
    exact hdu.le
  · rw [Metric.mem_closedBall, dist_comm]
    exact hdv.le
  · rw [Metric.mem_closedBall, dist_comm]
    exact hdw.le
  · simpa only [hu, hv, hab, Nat.cast_ofNat] using hS u v
  · simpa only [hu, hw, hac, Nat.cast_ofNat] using hS u w
  · simpa only [hv, hw, hbc, Nat.cast_ofNat] using hS v w

/-- Every point admits a good opposite-side singleton. More precisely,
its distance from every preimage of this singleton is at least 1+ε. -/
theorem opposite_good_singleton (S : α → Fin 6)
    (hS : ∀ x y, (graphDist (S x) (S y) : ℝ) ≤ dist x y)
    (ε : ℝ) (hpack : NoThreeNear (α := α) ε)
    (x : α) :
    ∃ s : Fin 6, s.val / 3 ≠ (S x).val / 3 ∧
      ∀ y, S y = s → 1+ε ≤ dist x y := by
  by_cases hx : (S x).val < 3
  · have hs : (S x).val / 3 = 0 := by omega
    have h := exists_far_of_triple S hS ε hpack x 3 4 5
      (by decide) (by decide) (by decide)
    rcases h with h | h | h
    · exact ⟨3, by rw [hs]; decide, h⟩
    · exact ⟨4, by rw [hs]; decide, h⟩
    · exact ⟨5, by rw [hs]; decide, h⟩
  · have hbound := (S x).isLt
    have hs : (S x).val / 3 = 1 := by omega
    have h := exists_far_of_triple S hS ε hpack x 0 1 2
      (by decide) (by decide) (by decide)
    rcases h with h | h | h
    · exact ⟨0, by rw [hs]; decide, h⟩
    · exact ⟨1, by rw [hs]; decide, h⟩
    · exact ⟨2, by rw [hs]; decide, h⟩

end FarmerJohnson.K33

namespace FarmerJohnson.K33

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [UniformConvexSpace V]

/-- The existence of a common ε for all K₃,₃-separated maps from
a uniformly convex space, smaller than any prescribed positive η. -/
theorem exists_good_singleton_gap (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < η ∧
      ∀ (S : V → Fin 6)
        (_ : ∀ x y, (graphDist (S x) (S y) : ℝ) ≤ dist x y) (x : V),
        ∃ s : Fin 6, s.val / 3 ≠ (S x).val / 3 ∧
          ∀ y, S y = s → 1+ε ≤ dist x y := by
  obtain ⟨ε, hε, hε1, hεη, hpack⟩ :=
    K33Packing.exists_closedBall_packing_gap_lt (V := V) η hη
  exact ⟨ε, hε, hε1, hεη, fun S hS x =>
    opposite_good_singleton S hS ε hpack x⟩

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.exists_far_of_triple
#print axioms FarmerJohnson.K33.opposite_good_singleton
#print axioms FarmerJohnson.K33.exists_good_singleton_gap
