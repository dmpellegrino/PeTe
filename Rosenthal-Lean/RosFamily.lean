import RosBlocks
import RosChoice
import RosMinkowski
import RosGeo
open Finset RosBridge
namespace RosFamily
variable {b m d : ℕ} {q : ℝ}
abbrev Family (m b d : ℕ) := Fin d → Equiv.Perm (Fin m × Fin b)

theorem fiber (σ : Family m b d) (t : Fin d) (j : Fin m) :
    blocks σ (t,j) = univ.filter fun i => ((σ t).symm i).1 = j := by
  ext x
  simp only [blocks,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨k,rfl⟩
    simp
  · intro hx
    exact ⟨((σ t).symm x).2, by rw [← hx]; simp⟩

theorem lower (σ : Family m b d) (hq : 1 < q) (hm : 0 < m) (hd : 0 < d)
    (z : Fin m × Fin b → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (1 / 2 : ℝ) * ((∑ i, z i ^ q) + (m : ℝ) ^ (1 - q) * (∑ i, z i) ^ q) ≤
      (1 / (d : ℝ)) * ∑ l, (∑ i ∈ blocks σ l, z i) ^ q := by
  rw [Fintype.sum_prod_type (f := fun l => (∑ i ∈ blocks σ l, z i) ^ q)]
  simp only [fiber]
  exact RosBlocks.partition_lower z hz hq.le hm hd (fun t i => ((σ t).symm i).1)

noncomputable def D (q : ℝ) := RosGeo.factor q (RosUniform.C q)

theorem lemma22 (hq : 1 < q) (hm : 0 < m) (hb : 0 < b) (hd : (b:ℝ)^(q-1) ≤ d) :
    ∃ σ : Family m b d, ∀ z : Fin m × Fin b → ℝ, (∀ i, 0 ≤ z i) →
      (univ.filter fun i => 0 < z i).card ≤ m →
      (∑ j, (∑ i ∈ blocks σ j, z i) ^ q) ^ (1 / q) ≤
      D q * (d:ℝ)^(1/q) * (∑ i, z i ^ q) ^ (1/q) := by
  obtain ⟨σ,hσ⟩ := RosChoice.lemma21 hq hm hb hd
  refine ⟨σ, ?_⟩
  intro z hz hs
  have hc := (RosUniform.pos q hq).le
  have hu := RosMinkowski.sparse_sum_from_counts (blocks σ) z hz hq.le
    (fun j => by rw [RosBridge.size,Fintype.card_fin]) hb hc hs hσ
  exact hu.trans (mul_le_mul_of_nonneg_right (RosGeo.geometric_sum hq hb hc hd)
    (Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _) _))
#print axioms lemma22
end RosFamily
