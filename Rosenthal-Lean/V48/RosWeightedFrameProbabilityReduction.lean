import RosWeightedFrameNetReduction
import RosUnion
open Finset
namespace RosWeighted
noncomputable section

def framePointBad {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k L : ℕ}
    (p B : ℝ) (T : Ω → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin L))
    (u : EuclideanSpace ℝ (Fin k)) : Finset Ω := by
  classical
  exact univ.filter fun ω =>
    ¬ ((1/2)*‖u‖ ≤ ‖T ω u‖/Real.sqrt L ∧ ‖T ω u‖/Real.sqrt L ≤ 2 ∧
      ((∑ i, ‖T ω u i‖^p)/(L:ℝ))^(1/p) ≤ B)

/-- Probabilistic Euclidean-frame existence reduces to a single-vector
failure estimate; all net, union-bound, norm extension and whitening
steps are deterministic or finite counting. -/
theorem frame_from_pointwise_probability (p A B : ℝ) (hp : 2 < p) (hB : 0 ≤ B)
    (h : ∀ k : ℕ, 0 < k → ∃ L : ℕ, (∃ e : ℕ, L = 2^e) ∧
      (L:ℝ) ≤ A*(k:ℝ)^(p/2) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (_ : Nonempty Ω)
        (T : Ω → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin L)),
      ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ ≤ 1 →
        RosUnion.mass (framePointBad p B T u) ≤ 1/(2*(33:ℝ)^k)) :
    EuclideanFrame p ℝ A (((16*B/15)^p)/(1/3)^p) := by
  classical
  apply frame_of_almost_isometry p A ((16*B/15)^p) (1/3) (by linarith)
    (Real.rpow_nonneg (by positivity) _) (by norm_num)
  intro k hk
  obtain ⟨L,hL,hcost,Ω,instF,instD,instN,T,hpoint⟩ := h k hk
  have hLpos : 0 < L := by obtain ⟨e,rfl⟩ := hL; positivity
  obtain ⟨D,hD,hcover,hcard⟩ := geometric_net (E := EuclideanSpace ℝ (Fin k)) 1 (1/16)
    (by norm_num) (by norm_num)
  rw [finrank_euclideanSpace_fin, show (1:ℝ)+2*1/(1/16)=33 by norm_num] at hcard
  let E := D.biUnion (framePointBad p B T)
  have hU : RosUnion.mass E ≤ (D.card:ℝ)*(1/(2*(33:ℝ)^k)) :=
    RosUnion.union_bound D _ _ (fun u hu => hpoint u (hD u hu))
  have hU' : RosUnion.mass E < 1 := by
    have h1 := hU.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/(2*(33:ℝ)^k)))
    have he : (33:ℝ)^k * (1/(2*(33:ℝ)^k)) = 1/2 := by field_simp <;> ring
    linarith
  have hn : E ≠ univ := by
    intro he
    have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [he,RosUnion.mass,card_univ,div_self hc.ne'] at hU'
    exact lt_irrefl _ hU'
  have hex : ∃ ω, ω ∉ E := by
    classical
    by_contra! hh
    exact hn (eq_univ_of_forall hh)
  obtain ⟨ω,hω⟩ := hex
  have hGood : ∀ u ∈ D, (1/2)*‖u‖ ≤ ‖T ω u‖/Real.sqrt L ∧ ‖T ω u‖/Real.sqrt L ≤ 2 ∧
      ((∑ i, ‖T ω u i‖^p)/(L:ℝ))^(1/p) ≤ B := by
    intro u hu
    classical
    by_contra hb
    apply hω
    apply mem_biUnion.mpr
    refine ⟨u,hu,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,hb⟩
  obtain ⟨hlow,hup⟩ := frame_net_to_almost_isometry p hp hLpos D hcover (T ω) B hB
    (fun u hu => ⟨(hGood u hu).1,(hGood u hu).2.1⟩)
    (fun u hu => (hGood u hu).2.2)
  exact ⟨L,hL,hcost,T ω,hlow,hup⟩

#print axioms frame_from_pointwise_probability
end
end RosWeighted
