import LPChunks.Main00
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Comparison with the all-one parameter in the balancing objective.
The distance term is nonnegative and its all-one value is at most M/2. -/
theorem balance_penalty {M : ℕ} (theta : Fin M → ℝ)
    (omega value : ℝ) (homega : 0 < omega) (hv : 0 ≤ value)
    (hmin : value + (4 / omega) * (∑ j, (1 - theta j)) ≤ (M : ℝ) / 2) :
    (∑ j, (1 - theta j)) ≤ omega * (M : ℝ) / 8 := by
  have h : (4 / omega) * (∑ j, (1 - theta j)) ≤ (M : ℝ) / 2 := by
    linarith only [hmin, hv]
  have h' := mul_le_mul_of_nonneg_left h homega.le
  have he : omega * (4 / omega) = 4 := by
    field_simp [ne_of_gt homega]
  rw [← mul_assoc, he] at h'
  linarith only [h']

/-- Counting discarded labels via the same threshold estimate already
used for graph neighborhoods. No minimizer existence is assumed proved. -/
theorem balance_discard_count {M : ℕ} (theta : Fin M → ℝ) (omega : ℝ)
    (htheta : ∀ j, theta j ≤ 1)
    (hbudget : (∑ j, (1 - theta j)) ≤ omega * (M : ℝ) / 8) :
    ((Finset.univ.filter (fun j => theta j < 1 / 2)).card : ℝ) ≤
      omega * (M : ℝ) / 4 := by
  classical
  have h := large_entries_count (Finset.univ : Finset (Fin M))
    (fun j => 1 - theta j) (1/2 : ℝ) (omega * (M : ℝ) / 8)
    (by norm_num) (fun j _ => sub_nonneg.mpr (htheta j)) hbudget
  have hs : Finset.univ.filter (fun j : Fin M => theta j < 1 / 2) ⊆
      Finset.univ.filter (fun j : Fin M => (1/2 : ℝ) ≤ 1 - theta j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, by linarith only [hj.2]⟩
  have hc : ((Finset.univ.filter (fun j : Fin M => theta j < 1 / 2)).card : ℝ) ≤
      ((Finset.univ.filter (fun j : Fin M => (1/2 : ℝ) ≤ 1 - theta j)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hs
  linarith only [hc, h]

/-- Reciprocal exponents of the interlaced moment balls, as defined
in the balancing section. The gap gives the output exponent bound r. -/
theorem reciprocal_interlace_gap (q J k m : ℝ) (hq : 0 < q) (hJ : 0 < J)
    (hkm : k + 1 ≤ m) :
    1 / (8*q*J) ≤
      (1/(2*q) - k/(8*q*J)) - (1/(2*q) - m/(8*q*J)) := by
  have hd : 0 < 8*q*J := by positivity
  have h := div_le_div_of_nonneg_right hkm hd.le
  rw [add_div] at h
  linarith only [h]

#print axioms balance_penalty
#print axioms balance_discard_count
#print axioms reciprocal_interlace_gap

end PTInterlace


namespace PTInterlace
open scoped BigOperators

/-- The Q-th power of the moment constraint in the joint variables. -/
noncomputable def balanceMoment {M d : ℕ} {ι : Type*}
    (a : Fin M → Fin d → ℝ) (Q : ι → ℝ)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ)) (i : ι) : ℝ :=
  ∑ j : Fin M, |z.1 j * (∑ l : Fin d, a j l * z.2 i l)| ^ Q i

theorem balanceMoment_continuous {M d : ℕ} {ι : Type*}
    (a : Fin M → Fin d → ℝ) (Q : ι → ℝ) (i : ι) (hQ : 0 ≤ Q i) :
    Continuous (fun z : (Fin M → ℝ) × (ι → Fin d → ℝ) =>
      balanceMoment a Q z i) := by
  unfold balanceMoment
  apply continuous_finset_sum
  intro j _
  apply (Real.continuous_rpow_const hQ).comp
  apply Continuous.abs
  apply Continuous.mul
  · exact (continuous_apply j).comp continuous_fst
  · apply continuous_finset_sum
    intro l _
    exact continuous_const.mul
      ((continuous_apply l).comp ((continuous_apply i).comp continuous_snd))

/-- A squared Euclidean radius bound bounds every coordinate. -/
theorem coordinate_bound_of_square_sum {d : ℕ} (x : Fin d → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hx : (∑ l, (x l)^2) ≤ L^2)
    (l : Fin d) : -L ≤ x l ∧ x l ≤ L := by
  have hs : (x l)^2 ≤ L^2 := le_trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ l)) hx
  constructor
  · by_contra! h
    have hp : 0 < (-L - x l) * (L - x l) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs, hp]
  · by_contra! h
    have hp : 0 < (x l - L) * (x l + L) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs, hp]

/-- Exact joint constraints for the minimization in equation balance.
The index i ranges over row/level pairs. -/
def balanceFeasible {M d : ℕ} {ι : Type*}
    (a : Fin M → Fin d → ℝ) (Q L : ι → ℝ) (R : ℝ) :
    Set ((Fin M → ℝ) × (ι → Fin d → ℝ)) :=
  {z | (∀ j, 0 ≤ z.1 j ∧ z.1 j ≤ 1) ∧
    ∀ i, (∑ l, (z.2 i l)^2) ≤ (L i)^2 ∧
      balanceMoment a Q z i ≤ (L i * R) ^ Q i}

theorem balanceFeasible_compact {M d : ℕ} {ι : Type*}
    (a : Fin M → Fin d → ℝ) (Q L : ι → ℝ) (R B : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hL : ∀ i, 0 ≤ L i)
    (hB : ∀ i, L i ≤ B) :
    IsCompact (balanceFeasible a Q L R) := by
  let C : Set ((Fin M → ℝ) × (ι → Fin d → ℝ)) :=
    Set.Icc ((fun _ => 0), (fun _ _ => -B))
            ((fun _ => 1), (fun _ _ => B))
  let T : Set ((Fin M → ℝ) × (ι → Fin d → ℝ)) :=
    ⋂ i, {z | (∑ l : Fin d, (z.2 i l)^2) ≤ (L i)^2} ∩
      {z | balanceMoment a Q z i ≤ (L i * R) ^ Q i}
  have hT : IsClosed T := by
    apply isClosed_iInter
    intro i
    apply IsClosed.inter
    · apply isClosed_le _ continuous_const
      apply continuous_finset_sum
      intro l _
      exact ((continuous_apply l).comp
        ((continuous_apply i).comp continuous_snd)).pow 2
    · exact isClosed_le (balanceMoment_continuous a Q i (hQ i)) continuous_const
  have heq : balanceFeasible a Q L R = C ∩ T := by
    ext z
    constructor
    · intro hz
      change (∀ j, 0 ≤ z.1 j ∧ z.1 j ≤ 1) ∧
        (∀ i, (∑ l, (z.2 i l)^2) ≤ (L i)^2 ∧
          balanceMoment a Q z i ≤ (L i * R) ^ Q i) at hz
      have hb : ∀ i l, -B ≤ z.2 i l ∧ z.2 i l ≤ B := by
        intro i l
        have h := coordinate_bound_of_square_sum (z.2 i) (L i)
          (hL i) (hz.2 i).1 l
        exact ⟨by linarith [h.1, hB i], h.2.trans (hB i)⟩
      refine ⟨?_, ?_⟩
      · change ((fun _ : Fin M => (0 : ℝ)), (fun _ : ι => fun _ : Fin d => -B)) ≤ z ∧
          z ≤ ((fun _ : Fin M => (1 : ℝ)), (fun _ : ι => fun _ : Fin d => B))
        exact ⟨⟨fun j => (hz.1 j).1, fun i l => (hb i l).1⟩,
          ⟨fun j => (hz.1 j).2, fun i l => (hb i l).2⟩⟩
      · exact Set.mem_iInter.mpr (fun i => hz.2 i)
    · rintro ⟨hz, ht⟩
      change ((fun _ : Fin M => (0 : ℝ)), (fun _ : ι => fun _ : Fin d => -B)) ≤ z ∧
        z ≤ ((fun _ : Fin M => (1 : ℝ)), (fun _ : ι => fun _ : Fin d => B)) at hz
      exact ⟨fun j => ⟨hz.1.1 j, hz.2.1 j⟩, fun i => Set.mem_iInter.mp ht i⟩
  rw [heq]
  exact isCompact_Icc.inter_right hT

/-- Joint objective: sum of squared projection distances plus the
linear penalty, with an arbitrary common distance normalization. -/
noncomputable def balanceObjective {M d : ℕ} {ι : Type*} [Fintype ι]
    (target : ι → Fin d → ℝ) (alpha D : ℝ)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ)) : ℝ :=
  alpha * (∑ i, ∑ l, (target i l - z.2 i l)^2) +
    D * (∑ j, (1 - z.1 j))

theorem balanceObjective_continuous {M d : ℕ} {ι : Type*} [Fintype ι]
    (target : ι → Fin d → ℝ) (alpha D : ℝ) :
    Continuous (balanceObjective (M := M) target alpha D) := by
  unfold balanceObjective
  apply Continuous.add
  · apply continuous_const.mul
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro l _
    have hcoord : Continuous (fun z : (Fin M → ℝ) × (ι → Fin d → ℝ) =>
        z.2 i l) :=
      (continuous_apply l).comp ((continuous_apply i).comp continuous_snd)
    have hconst : Continuous (fun _ : (Fin M → ℝ) × (ι → Fin d → ℝ) =>
        target i l) := continuous_const
    exact (hconst.sub hcoord).pow 2
  · apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    have hcoord : Continuous (fun z : (Fin M → ℝ) × (ι → Fin d → ℝ) =>
        z.1 j) := (continuous_apply j).comp continuous_fst
    have hconst : Continuous (fun _ : (Fin M → ℝ) × (ι → Fin d → ℝ) =>
        (1 : ℝ)) := continuous_const
    exact hconst.sub hcoord

/-- Existence of a joint balancing minimizer, without assuming continuity
of the infimum of the distance over the moving feasible sets. -/
theorem balance_joint_min_exists {M d : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R B alpha D : ℝ)
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 ≤ L i)
    (hB : ∀ i, L i ≤ B) (hR : 0 ≤ R) :
    ∃ z ∈ balanceFeasible a Q L R,
      IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z := by
  have hc := balanceFeasible_compact a Q L R B (fun i => (hQ i).le) hL hB
  have hn : (balanceFeasible a Q L R).Nonempty := by
    refine ⟨((fun _ => 1), (fun _ _ => 0)), ?_⟩
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun i => ⟨?_, ?_⟩⟩
    · simpa using sq_nonneg (L i)
    · have hp := Real.rpow_nonneg (mul_nonneg (hL i) hR) (Q i)
      simpa [balanceMoment, Real.zero_rpow (ne_of_gt (hQ i))] using hp
  exact hc.exists_isMinOn hn (balanceObjective_continuous (M := M) target alpha D).continuousOn

#print axioms balanceMoment_continuous
#print axioms coordinate_bound_of_square_sum
#print axioms balanceFeasible_compact
#print axioms balanceObjective_continuous
#print axioms balance_joint_min_exists

end PTInterlace

