import RosWeightedEnvelopeBridge
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

/-- The deterministic conclusion of the V48 tail lemma once the two
uniform good-event estimates have been obtained. The last dyadic scale
has less than one expected exceptional row, hence there are none. -/
theorem tail_assembly (p gamma A P C : ℝ) (hp : 2 < p) (hg : 0 ≤ gamma)
    (hg1 : gamma < 1) (hpg : 1 < p*gamma)
    (N K : ℕ) (hN : Fintype.card I ≤ 2^N)
    (w : I → X → ℂ) (ω : PhaseSpace I X) (hD : 0 < largePrefixConstant gamma+2*A+5)
    (hEbound : moment p (pointEnvelope gamma N w ω) ≤ C*P)
    (hsmall : ∀ a ≤ K, (((univ.filter fun s : X => (2*A+5)*((2:ℝ)^a)^(1-gamma) <
      ‖phaseRow (fun i x => clipped (((2:ℝ)^a)^(-gamma)) (w i x)) ω s‖).card:ℝ) /
      Fintype.card X) ≤ ((2:ℝ)^a)^(1-p))
    (hterminal : (Fintype.card X:ℝ)*((2:ℝ)^K)^(1-p) < 1)
    (hP : 0 ≤ P) (hC : 0 ≤ C) :
    ∀ m : ℕ, tailMoment p (2*((largePrefixConstant gamma+2*A+5)*((2:ℝ)^m)^(1-gamma)))
      (fun s => ‖phaseRow w ω s‖) ≤
      (2:ℝ)^p*(C*P+dyadicTailConstant p gamma (largePrefixConstant gamma+2*A+5)*((2:ℝ)^m)^(1-p*gamma)) := by
  classical
  let D := largePrefixConstant gamma+2*A+5
  let T := fun s => ‖phaseRow w ω s‖
  let E := pointEnvelope gamma N w ω
  let W := fun s => max (T s-E s) 0
  have hcount (a : ℕ) (ha : a ≤ K) :
    (((univ.filter fun s : X => D*((2:ℝ)^a)^(1-gamma) < W s).card:ℝ) / Fintype.card X) ≤
      ((2:ℝ)^a)^(1-p) :=
    combined_exceptional_count gamma p A hg hg1 a N hN w ω (hsmall a ha) hD.le
  have hmax : ∀ s, W s ≤ D*((2:ℝ)^K)^(1-gamma) := by
    intro s
    by_contra! h
    let F := univ.filter fun s : X => D*((2:ℝ)^K)^(1-gamma) < W s
    have hc : 1 ≤ F.card := card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hc' : (1:ℝ) ≤ F.card := by exact_mod_cast hc
    have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hh := (div_le_iff₀ hX).mp (hcount K le_rfl)
    change (F.card:ℝ) ≤ ((2:ℝ)^K)^(1-p)*Fintype.card X at hh
    nlinarith
  intro m
  by_cases hm : m ≤ K
  · exact uniform_tail_from_count p gamma D P C (by linarith) hpg hD T E
      (fun s => norm_nonneg _) (pointEnvelope_nonneg gamma N w ω) hEbound m K hm hmax
      (fun a ha => hcount a (mem_Ico.mp ha).2.le)
  · have hmax' : ∀ s, W s ≤ D*((2:ℝ)^m)^(1-gamma) := by
      intro s
      refine (hmax s).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
    have ht := uniform_tail_from_count p gamma D P C (by linarith) hpg hD T E
      (fun s => norm_nonneg _) (pointEnvelope_nonneg gamma N w ω) hEbound m m le_rfl hmax'
      (by simp)
    exact ht

#print axioms tail_assembly
end
end RosWeighted
