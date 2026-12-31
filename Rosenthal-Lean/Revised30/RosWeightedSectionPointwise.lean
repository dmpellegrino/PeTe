import RosWeightedSectionPScaled
import RosWeightedSectionWeightedConc
open Finset
namespace RosWeighted
noncomputable section

def sectionRandomMap {k n q : ℕ} (ω : Fin n → (Fin (k*q) → Bool)) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin n → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp
    ((frameSignMatrix ω).comp (sectionSplitLinear k q))

theorem sectionRandomMap_apply {k n q : ℕ} (ω : Fin n → (Fin (k*q) → Bool))
    (u : EuclideanSpace ℝ (Fin k)) (i : Fin n) :
    sectionRandomMap ω u i = RosKh.S (sectionSplit q (fun j => u j)) (ω i) := by
  rfl

def sectionPointBad {k n q : ℕ} (p δ R : ℝ) (a : Fin n → ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : Finset (Fin n → (Fin (k*q) → Bool)) := by
  classical
  exact univ.filter fun ω =>
    ¬ (|(∑ i, |sectionRandomMap ω u i|^p)-rosGaussianRealBeta p*(n:ℝ)| ≤ δ*R^(p/2) ∧
      |(∑ i, a i*(sectionRandomMap ω u i)^2)-(∑ i,a i)| ≤ δ*R)

theorem section_split_pointwise_concentration (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ (k n : ℕ) (hn : 0 < n)
      (a : Fin n → ℝ) (R : ℝ) (u : EuclideanSpace ℝ (Fin k)),
      1 ≤ R → (n:ℝ) ≤ R^(p/2) → ∑ i, a i ≤ R → (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
      ‖u‖ = 1 → RosUnion.mass (sectionPointBad (q:=q) p δ R a u) ≤ 4*Real.exp (-c*R) := by
  classical
  obtain ⟨q,hq,hsplit⟩ := section_split_gaussian_mean p (δ/2) hp (by positivity)
  obtain ⟨cP,hcP,hP⟩ := section_p_scaled_concentration p (δ/2) hp (by positivity)
  obtain ⟨cS,hcS,hS⟩ := section_weighted_square_concentration δ hδ
  let c := min cP cS
  have hc : 0 < c := lt_min hcP hcS
  refine ⟨q,c,hq,hc,?_⟩
  intro k n hn a R u hR hRn hRa ha ha1 hu
  let v := sectionSplit q (fun i => u i)
  have hunit : ∑ i, (u i)^2 = 1 := by
    have hh := euclidean_norm_sq u
    rw [hu,one_pow] at hh
    simpa [Real.norm_eq_abs,sq_abs] using hh.symm
  obtain ⟨hv,hβ⟩ := hsplit k (fun i => u i) hunit
  let P := fun ω : Fin n → (Fin (k*q) → Bool) => ∑ i, |RosKh.S v (ω i)|^p
  let S := fun ω : Fin n → (Fin (k*q) → Bool) => ∑ i, a i*(RosKh.S v (ω i))^2
  let B := rosGaussianRealBeta p
  let μ := sectionRowMean p v
  let V := R^(p/2)
  let A := ∑ i, a i
  have hμ : |μ-B| ≤ δ/2 := hβ
  have hμn : |μ*(n:ℝ)-B*(n:ℝ)| ≤ (δ/2)*(n:ℝ) := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)
  have hμV : |μ*(n:ℝ)-B*(n:ℝ)| ≤ (δ/2)*V :=
    hμn.trans (mul_le_mul_of_nonneg_left hRn (by positivity))
  let E₁ := univ.filter fun ω => μ*(n:ℝ)+(δ/2)*V ≤ P ω
  let E₂ := univ.filter fun ω => P ω ≤ μ*(n:ℝ)-(δ/2)*V
  let E₃ := univ.filter fun ω => A+δ*R ≤ S ω
  let E₄ := univ.filter fun ω => S ω ≤ A-δ*R
  obtain ⟨hE₁,hE₂⟩ := hP (k*q) n hn v R hv.le hR hRn
  obtain ⟨hE₃,hE₄⟩ := hS (k*q) n v a R hRa hv ha ha1
  have hsub : sectionPointBad (q:=q) p δ R a u ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro ω hω
    by_cases hbad : ω ∈ E₁ ∪ E₂ ∪ E₃ ∪ E₄
    · exact hbad
    exfalso
    simp only [mem_union,not_or,E₁,E₂,E₃,E₄,mem_filter,mem_univ,true_and,not_le] at hbad
    have hdiff : |P ω - μ*(n:ℝ)| ≤ (δ/2)*V := abs_le.mpr ⟨by linarith [hbad.1.1.2],by linarith [hbad.1.1.1]⟩
    have hdiff' : |P ω-B*(n:ℝ)| ≤ δ*V := by
      rw [show P ω-B*(n:ℝ) = (P ω-μ*(n:ℝ))+(μ*(n:ℝ)-B*(n:ℝ)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hsdiff : |S ω-A| ≤ δ*R := abs_le.mpr ⟨by linarith [hbad.2],by linarith [hbad.1.2]⟩
    exact (mem_filter.mp hω).2 (by simpa only [sectionRandomMap_apply] using And.intro hdiff' hsdiff)
  have hm : RosUnion.mass (sectionPointBad (q:=q) p δ R a u) ≤
      RosUnion.mass (E₁ ∪ E₂ ∪ E₃ ∪ E₄) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
  have hU : RosUnion.mass (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤
      RosUnion.mass E₁ + RosUnion.mass E₂ + RosUnion.mass E₃ + RosUnion.mass E₄ := by
    unfold RosUnion.mass
    rw [← add_div,← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (card_union_le (E₁ ∪ E₂ ∪ E₃) E₄).trans
      (Nat.add_le_add_right ((card_union_le (E₁ ∪ E₂) E₃).trans
        (Nat.add_le_add_right (card_union_le E₁ E₂) _)) _)
  have hcp : Real.exp (-cP*R) ≤ Real.exp (-c*R) := Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_right (min_le_left cP cS) (show 0 ≤ R by linarith)
    dsimp [c]; linarith)
  have hcs : Real.exp (-cS*R) ≤ Real.exp (-c*R) := Real.exp_le_exp.mpr (by
    have hh := mul_le_mul_of_nonneg_right (min_le_right cP cS) (show 0 ≤ R by linarith)
    dsimp [c]; linarith)
  refine hm.trans (hU.trans ?_)
  change RosUnion.mass E₁ ≤ Real.exp (-cP*R) at hE₁
  change RosUnion.mass E₂ ≤ Real.exp (-cP*R) at hE₂
  change RosUnion.mass E₃ ≤ Real.exp (-cS*R) at hE₃
  change RosUnion.mass E₄ ≤ Real.exp (-cS*R) at hE₄
  linarith [hE₁.trans hcp,hE₂.trans hcp,hE₃.trans hcs,hE₄.trans hcs]

#print axioms section_split_pointwise_concentration
end
end RosWeighted
