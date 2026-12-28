import RosWeightedSectionNet
import RosUnion
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def sectionNormBad {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k n : ℕ}
    (w : Fin n → ℝ) (A : ℝ)
    (T : Ω → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin n → ℝ)) (u : EuclideanSpace ℝ (Fin k)) : Finset Ω := by
  classical
  exact univ.filter fun ω => ¬ ((3/4)*A*‖u‖ ≤ X p w (T ω u) ∧ X p w (T ω u) ≤ (5/4)*A)
theorem section_from_probability {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {n k : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (A : ℝ) (hA : 0 < A)
    (T : Ω → EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin n → ℝ))
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : (129:ℝ)^k*ε < 1)
    (hpoint : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ ≤ 1 →
      RosUnion.mass (sectionNormBad p w A T u) ≤ ε) :
    SectionFits p w 2 k := by
  classical
  obtain ⟨D,hD,hcover,hcard⟩ := geometric_net (E := EuclideanSpace ℝ (Fin k)) 1 (1/64) (by norm_num) (by norm_num)
  rw [finrank_euclideanSpace_fin,show (1:ℝ)+2*1/(1/64)=129 by norm_num] at hcard
  let E := D.biUnion (sectionNormBad p w A T)
  have hU : RosUnion.mass E < 1 :=
    (RosUnion.union_bound D _ ε (fun u hu => hpoint u (hD u hu))).trans_lt
      ((mul_le_mul_of_nonneg_right hcard hε).trans_lt hbudget)
  have hn : E ≠ univ := by
    intro he
    have hc : 0 < (Fintype.card Ω:ℝ) := by exact_mod_cast Fintype.card_pos
    rw [he,RosUnion.mass,card_univ,div_self hc.ne'] at hU
    exact lt_irrefl _ hU
  obtain ⟨ω,hω⟩ : ∃ ω, ω ∉ E := by
    by_contra! h
    exact hn (eq_univ_of_forall h)
  apply section_net_to_fits p w hw A hA D hcover (T ω)
  intro u hu
  by_contra hb
  exact hω (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)
#print axioms section_from_probability
end
end RosWeighted
