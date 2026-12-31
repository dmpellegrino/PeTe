import RosWeightedListReindex
import RosWeightedRank
open Finset
namespace RosWeighted
noncomputable section
variable {M J : ℕ} {l : Fin J → ℕ}

def smallFinBad (q : (j : Fin J) → Fin M → Fin (l j)) (K : ℕ)
    (p A gamma : ℝ) : Finset (PhaseSpace (Fin J) (Fin M)) :=
  let Q := padListFunction l q
  ((range (K+1)).biUnion fun k =>
      smallRisk (paddedRounded (Icc 1 J) (padListLength l) Q (2^k) gamma) (2^k) p A gamma).map
        (phaseReindex (X := Fin M) (listIndexEquiv J)).symm.toEmbedding

theorem smallFinBad_mass (q : (j : Fin J) → Fin M → Fin (l j)) (K L : ℕ)
    (p A gamma : ℝ) (hM : 0 < M) (hp : 2 < p) (hg : 2*gamma ≤ 1)
    (hA : roundingEntropyConstant p+p+9 ≤ A) (hJ : J < 2^L)
    (hmono : Antitone l)
    (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ 1) :
    RosUnion.mass (smallFinBad q K p A gamma) ≤ 1/15 := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  unfold smallFinBad
  rw [mass_map_equiv]
  apply padded_uniform_mass _ _ _ _ L p A gamma hp hg hA
  · intro j hj
    exact (mem_Icc.mp hj).2.trans_lt hJ
  · intro j hj
    simp only [Fintype.card_fin]
    by_cases h : j ∈ Icc 1 J
    · simp only [padListLength,dif_pos h]
      have hr := rank_length_decay hp (show (0:ℝ)<M by exact_mod_cast hM)
        (by norm_num : (0:ℝ)≤1) le_rfl (fun i => (l i:ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun i k hik => Nat.cast_le.mpr (hmono hik)) hbudget ((listIndexEquiv J).symm ⟨j,h⟩)
      have he : ((listIndexEquiv J).symm ⟨j,h⟩).val+1 = j := by
        have := congrArg Subtype.val ((listIndexEquiv J).apply_symm_apply ⟨j,h⟩)
        exact this
      simpa [he] using hr
    · simp [padListLength,h]
      positivity

theorem smallFin_good (q : (j : Fin J) → Fin M → Fin (l j))
    (w : (j : Fin J) → Fin (l j) → ℂ)
    (K : ℕ) (p A gamma : ℝ) (hM : 0 < M)
    (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (hV : powerMoment 2 (fun j x => ‖w j x‖) ≤ 1)
    (ω : PhaseSpace (Fin J) (Fin M)) (hω : ω ∉ smallFinBad q K p A gamma)
    (a : ℕ) (ha : a ≤ K) :
    (((univ.filter fun s : Fin M => (2*A+5)*((2:ℝ)^a)^(1-gamma) <
      ‖phaseRow (fun i x => clipped (((2:ℝ)^a)^(-gamma)) (w i (q i x))) ω s‖).card:ℝ) /
      M) ≤ ((2:ℝ)^a)^(1-p) := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let e := listIndexEquiv J
  let Q := padListFunction l q
  let W := padListValues l w
  let ω' := phaseReindex (X := Fin M) e ω
  have hgood : ω' ∉ smallRisk (paddedRounded (Icc 1 J) (padListLength l) Q (2^a) gamma) (2^a) p A gamma := by
    intro hh
    apply hω
    unfold smallFinBad
    refine mem_map.mpr ⟨ω',mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),hh⟩,?_⟩
    exact (phaseReindex (X := Fin M) e).symm_apply_apply ω
  have hmass : (∑ i : ↥(Icc 1 J : Finset ℕ), (∑ x, ‖W i (Q i x)‖^2)/(Fintype.card (Fin M):ℝ)) ≤ 1 := by
    simp only [Fintype.card_fin,Q,W,padList_eval]
    have he := e.symm.sum_comp (fun i : Fin J => (∑ x, ‖w i (q i x)‖^2)/(M:ℝ))
    change (∑ i : ↥(Icc 1 J : Finset ℕ), (∑ x, ‖w (e.symm i) (q (e.symm i) x)‖^2)/(M:ℝ)) ≤ 1
    rw [he]
    simp_rw [balanced_mean hM (hl _) (hd _) (q _) (hq _) (fun x => ‖w _ x‖^2)]
    simpa [powerMoment,Real.rpow_two] using hV
  have h := small_original_good_of_not_risk (Icc 1 J) (padListLength l) Q W (2^a)
    (by positivity) p A gamma ω' hmass hgood
  have he (s : Fin M) : phaseRow (fun i x => clipped ((((2:ℕ)^a:ℕ):ℝ)^(-gamma)) (W i (Q i x))) ω' s =
      phaseRow (fun i x => clipped (((2:ℝ)^a)^(-gamma)) (w i (q i x))) ω s := by
    simp only [W,Q,padList_eval,Nat.cast_pow,Nat.cast_ofNat]
    exact phaseRow_reindex e (fun i x => clipped (((2:ℝ)^a)^(-gamma)) (w i (q i x))) ω s
  simp only [Nat.cast_pow,Nat.cast_ofNat] at he
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Fintype.card_fin,he] using h

#print axioms smallFinBad_mass
#print axioms smallFin_good
end
end RosWeighted
