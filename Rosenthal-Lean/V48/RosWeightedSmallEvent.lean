import RosWeightedRowTest
import RosUnion
open Finset
namespace RosWeighted
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

def exceptionalRows (v : I → X → ℂ) (ω : PhaseSpace I X) (t : ℝ) : Finset X :=
  univ.filter (fun s => 2*t < ‖phaseRow v ω s‖)

def smallManyRows (v : I → X → ℂ) (t : ℝ) (h : ℕ) : Finset (PhaseSpace I X) :=
  univ.filter (fun ω => h ≤ (exceptionalRows v ω t).card)

theorem fixed_row_test_mass (v : I → X → ℂ) (S : Finset X) (theta : ↥S → Fin 4)
    (b t : ℝ) (hb : 0 ≤ b)
    (hsmall : ∀ i x, b*‖v i x‖ ≤ 1)
    (hmass : (∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ)) ≤ 1) :
    RosUnion.mass (univ.filter (fun ω : PhaseSpace I X => S.card*(b*t) ≤ rowTest v S theta b ω)) ≤
      Real.exp (S.card*b^2-S.card*(b*t)) := by
  exact finite_exp_markov (rowTest v S theta b) _ _
    (global_row_mgf S v b hb hsmall hmass theta)

theorem smallManyRows_mass (v : I → X → ℂ) (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hsmall : ∀ i x, b*‖v i x‖ ≤ 1)
    (hmass : (∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ)) ≤ 1) (h : ℕ) :
    RosUnion.mass (smallManyRows v t h) ≤
      (Nat.choose (Fintype.card X) h : ℝ)*(4:ℝ)^h*Real.exp (h*b^2-h*(b*t)) := by
  classical
  let F (S : Finset X) : Finset (PhaseSpace I X) :=
    (univ : Finset (↥S → Fin 4)).biUnion fun theta =>
      univ.filter (fun ω => S.card*(b*t) ≤ rowTest v S theta b ω)
  have hsubset : smallManyRows v t h ⊆ (univ.powersetCard h).biUnion F := by
    intro ω hω
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (mem_filter.mp hω).2
    have hphase : ∀ s : ↥S, ∃ q : Fin 4, t < phaseProjection (phaseRow v ω s.val) q := by
      intro s
      exact phaseProjection_select _ t ht (mem_filter.mp (hS s.property)).2
    choose theta htheta using hphase
    apply mem_biUnion.mpr
    refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,mem_biUnion.mpr ⟨theta,mem_univ _,?_⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold rowTest
    calc
      _ = ∑ s : ↥S, b*t := by simp [Fintype.card_coe,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (htheta s).le hb
  have hf : ∀ S ∈ (univ : Finset X).powersetCard h,
      RosUnion.mass (F S) ≤ (4:ℝ)^h*Real.exp (h*b^2-h*(b*t)) := by
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    unfold F
    have hcard : (((univ : Finset (↥S → Fin 4)).card):ℝ) = (4:ℝ)^h := by
      simp [Fintype.card_fun,Fintype.card_coe,hc]
    rw [← hcard]
    apply RosUnion.union_bound
    intro theta htheta
    rw [← hc]
    exact fixed_row_test_mass v S theta b t hb hsmall hmass
  have hmono : RosUnion.mass (smallManyRows v t h) ≤
      RosUnion.mass ((univ : Finset X).powersetCard h |>.biUnion F) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsubset) (Nat.cast_nonneg _)
  refine hmono.trans ((RosUnion.union_bound _ F _ hf).trans_eq ?_)
  rw [card_powersetCard,card_univ]
  ring

#print axioms fixed_row_test_mass
#print axioms smallManyRows_mass
end
end RosWeighted
