module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.Seminorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section
open scoped BigOperators
open Set

namespace APSS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact volumetric bound needed in the manuscript. Mathlib already proves its
rescaled version for one-separated subsets of the ball of radius two. -/
theorem card_le_halfSeparated_unitBall [FiniteDimensional ℝ E] (N : Finset E)
    (hN : ∀ x ∈ N, ‖x‖ ≤ 1)
    (hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → (1/2 : ℝ) ≤ ‖x-y‖) :
    N.card ≤ 5 ^ Module.finrank ℝ E := by
  classical
  let f : E → E := fun x => (2 : ℝ) • x
  have hf : Function.Injective f := by
    intro x y h
    have h' := congrArg (fun z : E => (1/2 : ℝ) • z) h
    simpa [f, smul_smul] using h'
  rw [← Finset.card_image_of_injective N hf]
  apply Besicovitch.card_le_of_separated
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have := hN x hx
    simp only [f, norm_smul, Real.norm_ofNat]
    linarith
  · intro c hc d hd hcd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have hxy : x ≠ y := fun he => hcd (congrArg f he)
    have := hsep x hx y hy hxy
    simp only [f, ← smul_sub, norm_smul, Real.norm_ofNat]
    linarith

/-- Every finite-dimensional real normed unit ball has a half-net of cardinality
at most five to the dimension. No choice of Euclidean norm is required. -/
theorem exists_halfNet_unitBall [FiniteDimensional ℝ E] :
    ∃ N : Finset E, N.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ x ∈ N, ‖x‖ ≤ 1) ∧
      (∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x-y‖ ≤ (1/2 : ℝ)) := by
  classical
  let P (N : Finset E) : Prop :=
    (∀ x ∈ N, ‖x‖ ≤ 1) ∧
    (∀ x ∈ N, ∀ y ∈ N, x ≠ y → (1/2 : ℝ) ≤ ‖x-y‖)
  let C : Set ℕ := { k | ∃ N : Finset E, P N ∧ k = N.card }
  have hC : C ⊆ Set.Iic (5 ^ Module.finrank ℝ E) := by
    rintro k ⟨N, hN, rfl⟩
    exact card_le_halfSeparated_unitBall N hN.1 hN.2
  have hCf : C.Finite := by
    refine (Finset.range (5 ^ Module.finrank ℝ E + 1)).finite_toSet.subset ?_
    intro k hk
    have hk' : k ≤ 5 ^ Module.finrank ℝ E := hC hk
    simpa using Nat.lt_succ_of_le hk' 
  have hCn : C.Nonempty := ⟨0, ∅, by simp [P], by simp⟩
  obtain ⟨k, ⟨N, hN, hk⟩, hmax⟩ :=
    Set.exists_max_image C (fun k => k) hCf hCn
  refine ⟨N, card_le_halfSeparated_unitBall N hN.1 hN.2, hN.1, ?_⟩
  intro x hx
  by_contra! h
  have hxN : x ∉ N := by
    intro hmem
    have := h x hmem
    norm_num at this
  have hins : P (insert x N) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hN.1 y hy
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        rcases Finset.mem_insert.mp hz with he | hz'
        · exact (hyz he.symm).elim
        · exact (h z hz').le
      · rcases Finset.mem_insert.mp hz with he | hz'
        · subst z
          rw [norm_sub_rev]
          exact (h y hy').le
        · exact hN.2 y hy' z hz' hyz
  have hcard : (insert x N).card ∈ C := ⟨insert x N, hins, rfl⟩
  have hle : (insert x N).card ≤ k := hmax _ hcard
  rw [Finset.card_insert_of_notMem hxN, hk] at hle
  omega

/-- The manuscript's half-net reduction for an arbitrary real seminorm. The boundedness
hypothesis concerns only its values on the set being discretized. -/
theorem seminorm_sSup_le_two_net {B : Set E} (F : Seminorm ℝ E)
    (hB : B.Nonempty) (hb : BddAbove (F '' B))
    (N : Finset E) (_hN : (↑N : Set E) ⊆ B)
    (hcover : ∀ x ∈ B, ∃ y ∈ N, ∃ z ∈ B, x = y + (1/2 : ℝ) • z)
    (M : ℝ) (hM : ∀ y ∈ N, F y ≤ M) :
    sSup (F '' B) ≤ 2 * M := by
  have hsup : ∀ z ∈ B, F z ≤ sSup (F '' B) :=
    fun z hz => le_csSup hb ⟨z, hz, rfl⟩
  have hbound : sSup (F '' B) ≤ M + (1/2 : ℝ) * sSup (F '' B) := by
    apply csSup_le (hB.image _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, hxyz⟩ := hcover x hx
    calc
      F x = F (y + (1/2 : ℝ) • z) := by rw [hxyz]
      _ ≤ F y + F ((1/2 : ℝ) • z) := map_add_le_add F _ _
      _ = F y + (1/2 : ℝ) * F z := by
        rw [map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
      _ ≤ M + (1/2 : ℝ) * sSup (F '' B) := by
        linarith [hM y hy, hsup z hz]
  linarith

/-- Half-net reduction specialized to the closed unit ball, using the distance
form of the net hypothesis. -/
theorem seminorm_sSup_unitBall_le_two_net (F : Seminorm ℝ E)
    (hb : BddAbove (F '' { x : E | ‖x‖ ≤ 1 })) (N : Finset E)
    (hN : ∀ x ∈ N, ‖x‖ ≤ 1)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x-y‖ ≤ (1/2 : ℝ))
    (M : ℝ) (hM : ∀ y ∈ N, F y ≤ M) :
    sSup (F '' { x : E | ‖x‖ ≤ 1 }) ≤ 2 * M := by
  refine seminorm_sSup_le_two_net F ⟨0, by simp⟩ hb N hN ?_ M hM
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hcover x hx
  refine ⟨y, hy, (2 : ℝ) • (x-y), ?_, ?_⟩
  · simp only [mem_setOf_eq, norm_smul, Real.norm_ofNat]
    linarith
  · rw [smul_smul]
    norm_num

/-- A net selected independently of the seminorm, hence in particular independently
of the random outcome in the uniform estimate. The conclusion uses a genuine finite maximum. -/
theorem exists_uniform_seminorm_halfNet [FiniteDimensional ℝ E] :
    ∃ (N : Finset E) (hN : N.Nonempty),
      N.card ≤ 5 ^ Module.finrank ℝ E ∧
      (∀ x ∈ N, ‖x‖ ≤ 1) ∧
      ∀ F : Seminorm ℝ E, BddAbove (F '' { x : E | ‖x‖ ≤ 1 }) →
        sSup (F '' { x : E | ‖x‖ ≤ 1 }) ≤ 2 * N.sup' hN F := by
  obtain ⟨N, hcard, hN, hcover⟩ := exists_halfNet_unitBall (E := E)
  obtain ⟨z, hz, _⟩ := hcover 0 (by simp)
  refine ⟨N, ⟨z,hz⟩, hcard, hN, ?_⟩
  intro F hb
  apply seminorm_sSup_unitBall_le_two_net F hb N hN hcover
  intro y hy
  exact Finset.le_sup' F hy

/-- Counting pairs (S,z) with z in the net for S, uniformly in the shape of each net. -/
theorem card_indexed_nets_le {ι : Type*} {V : ι → Type*}
    (S : Finset ι) (N : ∀ i, Finset (V i)) (h : ℕ)
    (hN : ∀ i ∈ S, (N i).card ≤ 5^h) :
    (S.sigma N).card ≤ S.card * 5^h := by
  rw [Finset.card_sigma]
  calc
    ∑ i ∈ S, (N i).card ≤ ∑ i ∈ S, 5^h :=
      Finset.sum_le_sum hN
    _ = S.card * 5^h := by simp

end APSS

#print axioms APSS.card_le_halfSeparated_unitBall
#print axioms APSS.exists_halfNet_unitBall
#print axioms APSS.seminorm_sSup_le_two_net
#print axioms APSS.seminorm_sSup_unitBall_le_two_net

#print axioms APSS.exists_uniform_seminorm_halfNet
#print axioms APSS.card_indexed_nets_le
