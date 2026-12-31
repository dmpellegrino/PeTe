import RosWeightedSectionNumerical
import RosWeightedSectionPointwise
import RosWeightedSampleLinear
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

/-- Probabilistic existence of a distortion-two Euclidean section at the
dimension permitted by the net cardinality. -/
theorem section_probability (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      (129:ℝ)^k*(4*Real.exp (-c*max ((n:ℝ)^(2/p.toReal)) (∑ i,(w i)^2))) < 1 →
      SectionFits p w 2 k := by
  classical
  let r := p.toReal
  have hr : 2 < r := hp
  have hr0 : 0 < r := by linarith
  let β := rosGaussianRealBeta r
  have hβ : 0 < β := rosGaussianRealBeta_pos r (by linarith)
  obtain ⟨δ,hδ,hnorm⟩ := section_norm_from_moments r β hr hβ
  obtain ⟨q,c,hq,hc,hpoint⟩ := section_split_pointwise_concentration r δ hr hδ
  refine ⟨c,hc,?_⟩
  intro n k hn w hw hw1 hbudget
  let a := fun i : Fin n => (w i)^2
  let S := ∑ i,a i
  let R := max ((n:ℝ)^(2/r)) S
  let A := max ((β*(n:ℝ))^(1/r)) (Real.sqrt S)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hR : 1 ≤ R := (Real.one_le_rpow (by exact_mod_cast hn) (by positivity : 0 ≤ 2/r)).trans (le_max_left _ _)
  have hRn : (n:ℝ) ≤ R^(r/2) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hnR.le (2/r)) (le_max_left ((n:ℝ)^(2/r)) S) (by positivity : 0 ≤ r/2)
    rw [← Real.rpow_mul hnR.le,show 2/r*(r/2)=1 by field_simp,Real.rpow_one] at hh
    exact hh
  have ha : ∀ i, 0 ≤ a i := fun i => sq_nonneg _
  have ha1 : ∀ i, a i ≤ 1 := fun i => by dsimp [a]; nlinarith [hw i,hw1 i,mul_nonneg (hw i) (sub_nonneg.mpr (hw1 i))]
  have hA : 0 < A := (Real.rpow_pos_of_pos (mul_pos hβ hnR) _).trans_le (le_max_left _ _)
  let T := sectionRandomMap (k:=k) (n:=n) (q:=q)
  apply section_from_probability p w hw A hA T (4*Real.exp (-c*R)) (by positivity) hbudget
  intro u hu
  by_cases hz : u = 0
  · have he : sectionNormBad p w A T u = ∅ := by
      ext ω
      simp only [sectionNormBad,mem_filter,mem_univ,true_and,not_mem_empty,hz,map_zero,norm_zero,mul_zero]
      have hX : X p w (0 : Fin n → ℝ) = 0 := by simp [X,RosComplex.lp]
      simp [hX,show 0 ≤ (5/4:ℝ)*A by positivity]
    rw [he,RosUnion.mass,card_empty,Nat.cast_zero,zero_div]
    positivity
  let x := ‖u‖⁻¹ • u
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hz
  have hx : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hnu.le),inv_mul_cancel₀ hnu.ne']
  have hux : u = ‖u‖ • x := by
    dsimp [x]; rw [smul_smul,mul_inv_cancel₀ hnu.ne',one_smul]
  have hsub : sectionNormBad p w A T u ⊆ sectionPointBad (q:=q) r δ R a x := by
    intro ω hω
    by_cases hb : ω ∈ sectionPointBad (q:=q) r δ R a x
    · exact hb
    exfalso
    have hg : |(∑ i, |T ω x i|^r)-β*(n:ℝ)| ≤ δ*R^(r/2) ∧
      |(∑ i, a i*(T ω x i)^2)-S| ≤ δ*R := by
      simpa only [sectionPointBad,mem_filter,mem_univ,true_and,not_not] using hb
    let P := ∑ i, |T ω x i|^r
    let Q := ∑ i, a i*(T ω x i)^2
    have hP : 0 ≤ P := sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have hQ : 0 ≤ Q := sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
    have hbnd := hnorm (n:ℝ) S R P Q hnR hS rfl hP hQ hg.1 hg.2
    have hX : X p w (T ω x) = max (P^(1/r)) (Real.sqrt Q) := by
      unfold X
      congr 1
      · unfold RosComplex.lp
        rw [PiLp.norm_eq_sum hr0]
        simp [P,Real.norm_eq_abs,r]
      · congr 1
        apply sum_congr rfl
        intro i hi
        dsimp [a]
        rw [mul_pow,sq_abs]
    rw [← hX] at hbnd
    change (3/4)*A ≤ X p w (T ω x) ∧ X p w (T ω x) ≤ (5/4)*A at hbnd
    have hscale : X p w (T ω u) = ‖u‖*X p w (T ω x) := by
      conv_lhs => rw [hux,map_smul,X_smul,Real.norm_of_nonneg hnu.le]
    apply (mem_filter.mp hω).2
    rw [hscale]
    constructor
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbnd.1 hnu.le
    · exact (mul_le_mul_of_nonneg_left hbnd.2 hnu.le).trans (by nlinarith)
  have hmono : RosUnion.mass (sectionNormBad p w A T u) ≤ RosUnion.mass (sectionPointBad (q:=q) r δ R a x) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
  exact hmono.trans (hpoint k n hn a R x hR hRn (le_max_right _ _) ha ha1 hx)

#print axioms section_probability
end
end RosWeighted
