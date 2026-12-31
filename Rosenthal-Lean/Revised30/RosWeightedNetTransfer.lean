import RosWeightedTwoRow
open Finset
namespace RosWeighted
noncomputable section

variable {E Ω : Type} [SeminormedAddCommGroup E] [DecidableEq E]
  [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

theorem net_extension (S : Set E) (D : Finset E) (rho t L₁ L₂ : ℝ)
    (hrho : 0 ≤ rho) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcover : ∀ x ∈ S, ∃ y ∈ D, ‖x-y‖ ≤ rho)
    (hD : ∀ y ∈ D, y ∈ S) (F G : E → ℝ)
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F x-F y| ≤ L₁*‖x-y‖)
    (hG : ∀ x ∈ S, ∀ y ∈ S, |G x-G y| ≤ L₂*‖x-y‖)
    (hnet : ∀ y ∈ D, |F y-G y| ≤ t) :
    ∀ x ∈ S, |F x-G x| ≤ t+(L₁+L₂)*rho := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hcover x hx
  have h1 := (hF x hx y (hD y hy)).trans (mul_le_mul_of_nonneg_left hxy hL₁)
  have h2 := (hG x hx y (hD y hy)).trans (mul_le_mul_of_nonneg_left hxy hL₂)
  have h3 := hnet y hy
  have he : F x-G x = (F x-F y)+(F y-G y)+(-(G x-G y)) := by ring
  rw [he]
  exact ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans (by rw [abs_neg]; nlinarith)

theorem net_bad_mass (D : Finset E) (F : Ω → E → ℝ) (G : E → ℝ)
    (t ε : ℝ) (hpoint : ∀ y ∈ D, RosUnion.mass (univ.filter fun ω => t < |F ω y-G y|) ≤ ε) :
    RosUnion.mass (D.biUnion fun y => univ.filter fun ω => t < |F ω y-G y|) ≤ (D.card:ℝ)*ε :=
  RosUnion.union_bound D _ ε hpoint

theorem net_good_of_not_bad (S : Set E) (D : Finset E) (rho t L₁ L₂ : ℝ)
    (hrho : 0 ≤ rho) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hcover : ∀ x ∈ S, ∃ y ∈ D, ‖x-y‖ ≤ rho)
    (hD : ∀ y ∈ D, y ∈ S) (F : Ω → E → ℝ) (G : E → ℝ)
    (ω : Ω) (hω : ω ∉ D.biUnion (fun y => univ.filter fun ω => t < |F ω y-G y|))
    (hF : ∀ x ∈ S, ∀ y ∈ S, |F ω x-F ω y| ≤ L₁*‖x-y‖)
    (hG : ∀ x ∈ S, ∀ y ∈ S, |G x-G y| ≤ L₂*‖x-y‖) :
    ∀ x ∈ S, |F ω x-G x| ≤ t+(L₁+L₂)*rho := by
  apply net_extension S D rho t L₁ L₂ hrho hL₁ hL₂ hcover hD (F ω) G hF hG
  intro y hy
  by_contra! h
  exact hω (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem truncation_error (p H : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (v : X → E) :
    0 ≤ moment p (fun s => ‖v s‖)-rowAverage (truncatedNormPower p H) v ∧
    moment p (fun s => ‖v s‖)-rowAverage (truncatedNormPower p H) v ≤
      tailMoment p H (fun s => ‖v s‖) := by
  unfold moment rowAverage tailMoment
  rw [← sub_div,← sum_sub_distrib]
  have hpoint (s : X) : 0 ≤ ‖v s‖^p-truncatedNormPower p H (v s) ∧
      ‖v s‖^p-truncatedNormPower p H (v s) ≤
        if H < ‖v s‖ then ‖v s‖^p else 0 := by
    rw [truncatedNormPower_eq p H hp hH]
    constructor
    · exact sub_nonneg.mpr (min_le_left _ _)
    · by_cases h : H < ‖v s‖
      · rw [if_pos h]
        exact sub_le_self _ (le_min (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hH _))
      · rw [if_neg h,min_eq_left (Real.rpow_le_rpow (norm_nonneg _) (le_of_not_gt h) hp),sub_self]
  exact ⟨div_nonneg (sum_nonneg fun s _ => (hpoint s).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (sum_le_sum fun s _ => (hpoint s).2) (Nat.cast_nonneg _)⟩

theorem rowAverage_lipschitz (p H : ℝ) (hp : 1 ≤ p) (hH : 0 ≤ H) (v w : X → E) :
    |rowAverage (truncatedNormPower p H) v-rowAverage (truncatedNormPower p H) w| ≤
      p*H^(p-1)*((∑ s, ‖v s-w s‖)/(Fintype.card X:ℝ)) := by
  unfold rowAverage
  have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ hc.le
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ =>
    truncatedNormPower_lipschitz p H hp hH (v s) (w s))

#print axioms net_good_of_not_bad
#print axioms truncation_error
#print axioms rowAverage_lipschitz
end
end RosWeighted
