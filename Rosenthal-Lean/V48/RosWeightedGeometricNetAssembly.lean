import RosWeightedGeometricNetLipschitz
open Finset
namespace RosWeighted
noncomputable section
variable {J : ℕ} {l : Fin J → ℕ} {K Ω : Type} [NormedField K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

theorem listGauge_net_selection (p rho t L₁ L₂ ε : ℝ) (hp : 1 ≤ p)
    (hrho : 0 < rho) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hε : 0 ≤ ε)
    (hl : ∀ j, 0 < l j) (hdim : Module.finrank ℝ K ≤ 2)
    (hbudget : (1+2/rho)^(2*(∑ j,l j))*ε ≤ 1/4)
    (E : Finset Ω) (hE : RosUnion.mass E ≤ 1/4)
    (F : Ω → ((j : Fin J) → Fin (l j) → K) → ℝ)
    (G : ((j : Fin J) → Fin (l j) → K) → ℝ)
    (hF : ∀ ω ∉ E, ∀ g h, |F ω g-F ω h| ≤ L₁*listGauge p (g-h))
    (hG : ∀ g h, |G g-G h| ≤ L₂*listGauge p (g-h))
    (hpoint : ∀ g, listGauge p g ≤ 1 →
      RosUnion.mass (univ.filter fun ω => t < |F ω g-G g|) ≤ ε) :
    ∃ ω ∉ E, ∀ g, listGauge p g ≤ 1 →
      |F ω g-G g| ≤ t+(L₁+L₂)*rho := by
  classical
  obtain ⟨D,hD,hcover,hcard⟩ := listGauge_net (K := K) p hp hl rho hrho
  let B := D.biUnion fun g => univ.filter fun ω => t < |F ω g-G g|
  have hB : RosUnion.mass B ≤ 1/4 := by
    refine (RosUnion.union_bound D _ ε (fun g hg => hpoint g (hD g hg))).trans ?_
    refine (mul_le_mul_of_nonneg_right (hcard.trans ?_) hε).trans hbudget
    apply pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity : 0 ≤ (2:ℝ)/rho))
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hdim
  have hU : RosUnion.mass (E ∪ B) ≤ RosUnion.mass E+RosUnion.mass B := by
    unfold RosUnion.mass
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le E B) (Nat.cast_nonneg _)
  obtain ⟨ω,hω⟩ := exists_outside_small_mass (E ∪ B) (by linarith)
  have hωE : ω ∉ E := fun h => hω (mem_union.mpr (Or.inl h))
  have hωB : ω ∉ B := fun h => hω (mem_union.mpr (Or.inr h))
  refine ⟨ω,hωE,?_⟩
  intro g hg
  obtain ⟨y,hy,hgy⟩ := hcover g hg
  have h1 := (hF ω hωE g y).trans (mul_le_mul_of_nonneg_left hgy hL₁)
  have h2 := (hG g y).trans (mul_le_mul_of_nonneg_left hgy hL₂)
  have h3 : |F ω y-G y| ≤ t := by
    by_contra hbad
    have hh := lt_of_not_ge hbad
    exact hωB (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  have he : F ω g-G g = (F ω g-F ω y)+(F ω y-G y)+(-(G g-G y)) := by ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans (by rw [abs_neg]; nlinarith)

#print axioms listGauge_net_selection
end
end RosWeighted
