import APSS_PittCompactProjections

open Set Filter
open scoped ENNReal Topology BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A fixed finite domain head has uniformly small output tails on the unit ball. -/
theorem pitt_finite_head_uniform_tail (hq : q ≠ ⊤) (T : SeqLp p →L[ℝ] SeqLp q)
    (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) (b : ℕ) :
    ∃ N : ℕ, b ≤ N ∧ ∀ x : SeqLp p, ‖x‖ ≤ 1 → ‖pittTail q N (T (pittProj p s x))‖ ≤ ε := by
  let δ := ε / (s.card + 1)
  have hδ : 0 < δ := by positivity
  have he : ∀ j ∈ s, ∀ᶠ N in atTop, ‖pittTail q N (T (lp.single p j (1:ℝ)))‖ < δ := by
    intro j hj
    have ht := (pittTail_tendsto hq (T (lp.single p j (1:ℝ)))).norm
    exact ht.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨N,hN,hsmall⟩ := ((eventually_ge_atTop b).and ((eventually_all_finset s).mpr he)).exists
  refine ⟨N,hN,?_⟩
  intro x hx
  rw [pittProj_eq_sum, map_sum, map_sum]
  refine (norm_sum_le s _).trans ?_
  calc
    _ ≤ ∑ j ∈ s, δ := by
      apply Finset.sum_le_sum
      intro j hj
      have heq : lp.single (E := fun _ : ℕ => ℝ) p j (x j) = x j • lp.single p j (1 : ℝ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [heq, map_smul, map_smul, norm_smul]
      have hcoord : ‖x j‖ ≤ 1 := (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x j).trans hx
      exact (mul_le_mul hcoord (hsmall j hj).le (norm_nonneg _) zero_le_one).trans_eq (one_mul δ)
    _ ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hn : (0:ℝ) ≤ s.card := by positivity
      dsimp [δ]
      calc
        (s.card : ℝ) * (ε/(s.card+1)) ≤ (s.card+1) * (ε/(s.card+1)) := by gcongr <;> linarith
        _ = ε := by field_simp

/-- Noncompactness produces arbitrarily distant finite disjoint input-and-output
blocks of uniformly large projected output, without needing any duality. -/
theorem pitt_noncompact_next_block (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (T : SeqLp p →L[ℝ] SeqLp q) (H : ¬ IsCompactOperator T) :
    ∃ ε > 0, ∀ a b : ℕ, ∃ a' b' : ℕ, ∃ x : SeqLp p,
      a ≤ a' ∧ b ≤ b' ∧ ‖x‖ ≤ 1 ∧
      (∀ j, j < a ∨ a' ≤ j → x j = 0) ∧
      ε ≤ ‖pittProj q (Finset.Ico b b') (T x)‖ := by
  have hfail := mt (pitt_compact_of_uniform_tail T) H
  push_neg at hfail
  obtain ⟨η,hη,hbad⟩ := hfail
  refine ⟨η/4,by positivity,?_⟩
  intro a b
  obtain ⟨N,hbN,hN⟩ := pitt_finite_head_uniform_tail hq T (Finset.range a) (ε := η/4) (by positivity) b
  obtain ⟨y,hy,hybig⟩ := hbad N
  let z := pittTail p a y
  have hz : ‖z‖ ≤ 1 := (pittTail_norm_le a y).trans hy
  have hydecomp : y = pittProj p (Finset.range a) y + z := by
    simp [z,pittTail,sub_apply]
  have hzbig : 3*η/4 < ‖pittTail q N (T z)‖ := by
    have hsum : ‖pittTail q N (T y)‖ ≤ ‖pittTail q N (T (pittProj p (Finset.range a) y))‖ + ‖pittTail q N (T z)‖ := by
      have E : pittTail q N (T y) =
          pittTail q N (T (pittProj p (Finset.range a) y)) + pittTail q N (T z) := by
        rw [← map_add, ← map_add, ← hydecomp]
      rw [E]
      exact norm_add_le _ _
    linarith [hN y hy]
  have hzt : Tendsto (fun n : ℕ => pittTail q N (T (pittProj p (Finset.range n) z))) atTop (𝓝 (pittTail q N (T z))) :=
    (pittTail q N).continuous.continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp (pittProj_tendsto hp z))
  have hbig : ∀ᶠ n : ℕ in atTop, η/2 < ‖pittTail q N (T (pittProj p (Finset.range n) z))‖ :=
    hzt.norm.eventually (lt_mem_nhds (by linarith))
  obtain ⟨a',ha',ha'big⟩ := ((eventually_ge_atTop a).and hbig).exists
  let x := pittProj p (Finset.range a') z
  have hx : ‖x‖ ≤ 1 := (pittProj_norm_le _ z).trans hz
  have hxzero (j : ℕ) (hj : j < a ∨ a' ≤ j) : x j = 0 := by
    dsimp [x,z]
    rw [pittProj_apply,pittTail_apply]
    rcases hj with h|h
    · simp [h]
    · simp [Finset.mem_range, Nat.not_lt.mpr h]
  have hout : Tendsto (fun n : ℕ => pittProj q (Finset.range n) (pittTail q N (T x))) atTop (𝓝 (pittTail q N (T x))) :=
    pittProj_tendsto hq _
  have hbig' : ∀ᶠ n : ℕ in atTop, η/4 < ‖pittProj q (Finset.range n) (pittTail q N (T x))‖ :=
    hout.norm.eventually (lt_mem_nhds (by change η/2 < ‖pittTail q N (T x)‖ at ha'big; linarith))
  obtain ⟨b',hb',hb'big⟩ := ((eventually_ge_atTop N).and hbig').exists
  refine ⟨a',b',x,ha',hbN.trans hb',hx,hxzero,?_⟩
  have heq : pittProj q (Finset.range b') (pittTail q N (T x)) = pittProj q (Finset.Ico N b') (T x) := by
    apply lp.ext
    funext j
    simp only [pittProj_apply,pittTail_apply,Finset.mem_range,Finset.mem_Ico]
    by_cases h1 : j < b' <;> by_cases h2 : j < N <;> simp [h1,h2,Nat.not_lt.mp]
  rw [heq] at hb'big
  refine hb'big.le.trans (lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' ?_)
  intro j
  rw [pittProj_apply,pittProj_apply]
  by_cases h : j ∈ Finset.Ico N b'
  · have h' : j ∈ Finset.Ico b b' := by
      rw [Finset.mem_Ico] at h ⊢
      exact ⟨hbN.trans h.1,h.2⟩
    simp [h,h']
  · simp [h]

#print axioms pitt_finite_head_uniform_tail
#print axioms pitt_noncompact_next_block
end
end APSS
