import RosWeightedPaddedEntropy
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

def paddedRounded (J : Finset ℕ) (l : ℕ → ℕ) (q : (i : ↥J) → X → Fin (l i.val))
    (R : ℕ) (gamma : ℝ) : Finset (↥J → X → ℂ) :=
  roundedFamily (fun i => l i.val)
    (fun i => paddedMesh R ((R:ℝ)^(-gamma)) i.val)
    ((R:ℝ)^(-gamma)) ((R:ℝ)^gamma) q

theorem padded_uniform_mass (J : Finset ℕ) (l : ℕ → ℕ)
    (q : (i : ↥J) → X → Fin (l i.val)) (N L : ℕ)
    (p A gamma : ℝ) (hp : 2 < p) (hg : 2*gamma ≤ 1)
    (hA : roundingEntropyConstant p+p+9 ≤ A)
    (hJ : ∀ j ∈ J, j < 2^L)
    (hl : ∀ j : ℕ, 0 < j → (l j:ℝ) ≤ (Fintype.card X:ℝ)*(j:ℝ)^(1-p)) :
    RosUnion.mass ((range N).biUnion fun k =>
      smallRisk (paddedRounded J l q (2^k) gamma) (2^k) p A gamma) ≤ 1/15 := by
  classical
  have hK : 0 ≤ roundingEntropyConstant p := by
    unfold roundingEntropyConstant
    have he : 0 < (p-2)/2 := by linarith
    have hq : (2:ℝ)^((2-p)/2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg (by positivity) (sub_nonneg.mpr hq.le)
  refine smallRisk_simultaneous_mass N (fun k => paddedRounded J l q (2^k) gamma)
    p A gamma (roundingEntropyConstant p) hp hg hK hA ?_ ?_
  · intro k hk
    have hR : 0 < (2:ℕ)^k := by positivity
    have hR' : (0:ℝ) < ((2:ℕ)^k:ℝ) := by exact_mod_cast hR
    have hB : 0 < (((2:ℕ)^k:ℕ):ℝ)^(-gamma) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _
    have hJ' : ∀ j ∈ J, j < 2^k*2^L := by
      intro j hj
      have hh := Nat.mul_le_mul_right (2^L) (Nat.one_le_pow k 2 (by decide))
      exact (hJ j hj).trans_le (by simpa using hh)
    have hc := padded_entropy_card J (2^k) L hR p (Fintype.card X)
      ((((2:ℕ)^k:ℕ):ℝ)^(-gamma)) ((((2:ℕ)^k:ℕ):ℝ)^gamma)
      hp (Nat.cast_nonneg _) hB l q hJ' (fun j hj => hl j (hR.trans_le (mem_Ico.mp hj).1))
    simpa [paddedRounded] using hc
  · intro k hk v hv
    have ha := (mem_filter.mp hv).2
    simpa using ha

theorem padded_uniform_exists (J : Finset ℕ) (l : ℕ → ℕ)
    (q : (i : ↥J) → X → Fin (l i.val)) (N L : ℕ)
    (p A gamma : ℝ) (hp : 2 < p) (hg : 2*gamma ≤ 1)
    (hA : roundingEntropyConstant p+p+9 ≤ A)
    (hJ : ∀ j ∈ J, j < 2^L)
    (hl : ∀ j : ℕ, 0 < j → (l j:ℝ) ≤ (Fintype.card X:ℝ)*(j:ℝ)^(1-p)) :
    ∃ ω : PhaseSpace ↥J X, ∀ k ∈ range N, ∀ v ∈ paddedRounded J l q (2^k) gamma,
      (exceptionalRows v ω (A*((2:ℝ)^k)^(1-gamma))).card <
        smallCut (Fintype.card X) (2^k) p := by
  classical
  let E := (range N).biUnion fun k => smallRisk (paddedRounded J l q (2^k) gamma) (2^k) p A gamma
  have hE : RosUnion.mass E ≤ 1/15 := padded_uniform_mass J l q N L p A gamma hp hg hA hJ hl
  have hne : E ≠ univ := by
    intro he
    have hc : (0:ℝ) < Fintype.card (PhaseSpace ↥J X) := by exact_mod_cast Fintype.card_pos
    rw [he,RosUnion.mass,card_univ,div_self hc.ne'] at hE
    norm_num at hE
  obtain ⟨ω,hω⟩ : ∃ ω, ω ∉ E := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  refine ⟨ω,?_⟩
  intro k hk v hv
  by_contra! h
  apply hω
  apply mem_biUnion.mpr
  refine ⟨k,hk,mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  simpa using h

#print axioms padded_uniform_mass
#print axioms padded_uniform_exists
end
end RosWeighted
