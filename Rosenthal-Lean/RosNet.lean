import RosEuclid
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.PiLp

open MeasureTheory Metric RosEuclid
namespace RosNet

variable {b : ℕ} {δ : ℝ}

noncomputable def toSpace : (Fin b → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin b) :=
  (WithLp.linearEquiv 2 ℝ (Fin b → ℝ)).symm

theorem norm_toSpace (x : Fin b → ℝ) : ‖toSpace x‖ = eucl x := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem dist_toSpace (x y : Fin b → ℝ) : dist (toSpace x) (toSpace y) = eucl (x-y) := by
  rw [dist_eq_norm, ← map_sub, norm_toSpace]

/-- Volume comparison, with closed balls of radius δ/2 around unit vectors. -/
theorem packing (hδ : 0 < δ) (s : Finset (Fin b → ℝ)) (hu : ∀ x ∈ s, eucl x = 1)
    (hs : (s : Set (Fin b → ℝ)).Pairwise (fun x y => δ < eucl (x-y))) :
    (s.card : ℝ) ≤ ((δ/2 + 1)/(δ/2))^b := by
  let μ : Measure (EuclideanSpace ℝ (Fin b)) := volume
  let f : (Fin b → ℝ) → Set (EuclideanSpace ℝ (Fin b)) :=
    fun x => closedBall (toSpace x) (δ/2)
  have hd : (s : Set (Fin b → ℝ)).PairwiseDisjoint f := by
    intro x hx y hy hxy
    apply closedBall_disjoint_closedBall
    rw [dist_toSpace]
    linarith only [hs hx hy hxy]
  have hs' : (⋃ x ∈ s, f x) ⊆ closedBall 0 (δ/2 + 1) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    apply mem_closedBall.mpr
    apply (dist_triangle z (toSpace x) 0).trans
    refine add_le_add (mem_closedBall.mp hz) ?_
    rw [dist_zero_right, norm_toSpace, hu x hx]
  have hm := measureReal_mono (μ := μ) hs' measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at hm
  have hr : 0 < δ / 2 := by positivity
  have hr' : 0 < δ / 2 + 1 := by positivity
  simp only [f, μ.addHaar_real_closedBall _ hr.le, μ.addHaar_real_closedBall _ hr'.le,
    finrank_euclideanSpace, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul] at hm
  have hv : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  rw [← mul_assoc] at hm
  exact le_of_mul_le_mul_right hm hv

/-- Uniform exponential-size δ-net for every dimension. -/
theorem exists_net (hδ : 0 < δ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ b : ℕ, ∃ s : Finset (Fin b → ℝ),
      (∀ y ∈ s, eucl y = 1) ∧ s.card ≤ A^b ∧
        ∀ x : Fin b → ℝ, eucl x = 1 → ∃ y ∈ s, eucl (x-y) ≤ δ := by
  classical
  let A := ⌈(δ/2 + 1)/(δ/2)⌉₊
  have ha : (δ/2 + 1)/(δ/2) ≤ (A : ℝ) := Nat.le_ceil _
  have hA : 0 < A := Nat.lt_ceil.mpr (by simp; positivity)
  refine ⟨A,hA,?_⟩
  intro b
  have bound (s : Finset (Fin b → ℝ)) (hu : ∀ x ∈ s, eucl x = 1)
      (hs : (s : Set (Fin b → ℝ)).Pairwise (fun x y => δ < eucl (x-y))) :
      s.card ≤ A^b := by
    have h := (packing hδ s hu hs).trans (pow_le_pow_left₀ (by positivity) ha b)
    exact_mod_cast h
  by_contra! h
  have build (k : ℕ) : ∃ s : Finset (Fin b → ℝ), s.card = k ∧
      (∀ x ∈ s, eucl x = 1) ∧
      (s : Set (Fin b → ℝ)).Pairwise (fun x y => δ < eucl (x-y)) := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s,hk,hu,hs⟩ := ih
      obtain ⟨x,hx,hd⟩ := h s hu (bound s hu hs)
      have hn : x ∉ s := by
        intro hxs
        have hxx := hd x hxs
        rw [← dist_toSpace, dist_self] at hxx
        exact (lt_asymm hδ hxx)
      refine ⟨insert x s, by rw [Finset.card_insert_of_not_mem hn, hk], ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact hu y hy
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hs, fun y hy _ => ⟨hd y hy, ?_⟩⟩
        rw [← dist_toSpace, dist_comm, dist_toSpace]
        exact hd y hy
  obtain ⟨s, hk, hu, hs⟩ := build (A^b + 1)
  have hn := bound s hu hs
  omega

#print axioms exists_net
end RosNet
