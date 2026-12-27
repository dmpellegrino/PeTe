import RosFamily
import RosDense
import RosSort
open Finset RosFamily RosBridge
namespace RosPartition
noncomputable def upperConstant (q : ℝ) := (D q)^q * (2:ℝ)^(q-1)

theorem lemma23 {m b d : ℕ} {q : ℝ} (hq : 1 < q)
    (hm : 0 < m) (hb : 0 < b) (hd : (b:ℝ)^(q-1) ≤ d) :
    ∃ σ : Family m b d, ∀ z : Fin m × Fin b → ℝ, (∀ i, 0 ≤ z i) →
      let U := (∑ i, z i^q) + (m:ℝ)^(1-q)*(∑ i,z i)^q
      let V := (1/(d:ℝ)) * (∑ l, (∑ i ∈ blocks σ l, z i)^q)
      (1/2:ℝ) * U ≤ V ∧ V ≤ upperConstant q * U := by
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hd0 : 0 < d := by exact_mod_cast hd'
  obtain ⟨σ,hσ⟩ := lemma22 hq hm hb hd
  refine ⟨σ, ?_⟩
  intro z hz
  obtain ⟨y,hy,hs,he,hn⟩ := RosSort.decompose hm hb hq z hz
  have hc : 0 ≤ D q := RosGeo.factor_nonneg hq (RosUniform.pos q hq).le
  refine ⟨lower σ hq hm hd0 z hz, RosDense.upper (blocks σ) hq hm hd0 hc hσ z hz y hy ?_ he hn⟩
  intro l
  apply le_trans _ (hs l)
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,ne_of_gt (mem_filter.mp hi).2⟩
#print axioms lemma23

/-- Substitution in (2.4), for the actual ceiling and all inputs at once. -/
theorem squared_blocks {m b : ℕ} {p : ℝ} (hp : 2 < p) (hm : 0 < m) (hb : 0 < b) :
    let d := ⌈(b:ℝ)^(p/2-1)⌉₊
    ∃ σ : Family m b d, ∀ x : Fin m × Fin b → ℝ,
      let U := (∑ i, |x i|^p) + (m:ℝ)^(1-p/2)*(∑ i, x i ^ 2)^(p/2)
      let V := (1/(d:ℝ)) * (∑ l, (∑ i ∈ blocks σ l, x i ^ 2)^(p/2))
      (1/2:ℝ) * U ≤ V ∧ V ≤ upperConstant (p/2) * U := by
  obtain ⟨σ,hσ⟩ := lemma23 (show 1 < p/2 by linarith) hm hb (Nat.le_ceil _)
  refine ⟨σ, ?_⟩
  intro x
  have he : ∀ i, (x i ^ 2) ^ (p/2) = |x i|^p := by
    intro i
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    norm_num
    rw [show 2 * (p / 2) = p by ring]
  simpa only [he] using hσ (fun i => x i ^ 2) (fun i => sq_nonneg _)
#print axioms squared_blocks
end RosPartition
