/- Lemma 2.2: existence of a minimizer of the multiplier objective.
   Restricting to a compact sublevel box avoids extended-real calculus. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace QuditWeightsMinimizer
noncomputable section
open Classical
variable {V S : Type*} [Fintype V] [Fintype S]

def load (E : S → Finset V) (l : V → ℝ) (s : S) : ℝ := ∑ v ∈ E s, l v
def cost (E : S → Finset V) (a : S → ℝ) (l : V → ℝ) : ℝ :=
  (∑ v, l v) + ∑ s, (a s)^2 / load E l s
def Domain (E : S → Finset V) (a : S → ℝ) (l : V → ℝ) : Prop :=
  (∀ v, 0 ≤ l v) ∧ ∀ s, 0 < a s → 0 < load E l s
def boundedDomain (E : S → Finset V) (a : S → ℝ) (C : ℝ) : Set (V → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => C) ∩ ⋂ s : S, {l | (a s)^2 ≤ C * load E l s}

theorem load_nonneg (E : S → Finset V) (l : V → ℝ) (hl : ∀ v, 0 ≤ l v) (s : S) :
    0 ≤ load E l s := Finset.sum_nonneg (fun v _ => hl v)

theorem cost_nonneg (E : S → Finset V) (a : S → ℝ) (l : V → ℝ) (hl : Domain E a l) :
    0 ≤ cost E a l := by
  unfold cost
  exact add_nonneg (Finset.sum_nonneg fun v _ => hl.1 v)
    (Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (load_nonneg E l hl.1 s))

theorem cost_ge_coordinate (E : S → Finset V) (a : S → ℝ) (l : V → ℝ)
    (hl : Domain E a l) (v : V) : l v ≤ cost E a l := by
  unfold cost
  calc
    l v ≤ ∑ w, l w := Finset.single_le_sum (fun w _ => hl.1 w) (Finset.mem_univ v)
    _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ =>
      div_nonneg (sq_nonneg _) (load_nonneg E l hl.1 s))
theorem cost_ge_term (E : S → Finset V) (a : S → ℝ) (l : V → ℝ)
    (hl : Domain E a l) (s : S) : (a s)^2 / load E l s ≤ cost E a l := by
  unfold cost
  calc
    _ ≤ ∑ t, (a t)^2 / load E l t :=
      Finset.single_le_sum (fun t _ => div_nonneg (sq_nonneg _) (load_nonneg E l hl.1 t)) (Finset.mem_univ s)
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => hl.1 v)
theorem domain_one (E : S → Finset V) (a : S → ℝ) (hE : ∀ s, (E s).Nonempty) :
    Domain E a (fun _ => 1) := by
  constructor
  · intro v; norm_num
  · intro s _
    unfold load
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (hE s).card_pos
theorem bounded_of_sublevel (E : S → Finset V) (a : S → ℝ) (ha : ∀ s, 0 ≤ a s)
    (C : ℝ) (hC : 0 ≤ C) (l : V → ℝ) (hl : Domain E a l) (hc : cost E a l ≤ C) :
    l ∈ boundedDomain E a C := by
  refine ⟨⟨hl.1, fun v => (cost_ge_coordinate E a l hl v).trans hc⟩,?_⟩
  rw [Set.mem_iInter]
  intro s
  change (a s)^2 ≤ C * load E l s
  by_cases h : a s = 0
  · simpa [h] using mul_nonneg hC (load_nonneg E l hl.1 s)
  · have hp : 0 < a s := lt_of_le_of_ne (ha s) (Ne.symm h)
    exact (div_le_iff₀ (hl.2 s hp)).mp ((cost_ge_term E a l hl s).trans hc)

theorem bounded_in_domain (E : S → Finset V) (a : S → ℝ) (C : ℝ) (hC : 0 < C)
    (l : V → ℝ) (hl : l ∈ boundedDomain E a C) : Domain E a l := by
  refine ⟨hl.1.1,?_⟩
  intro s hs
  have h := Set.mem_iInter.mp hl.2 s
  change (a s)^2 ≤ C * load E l s at h
  have hp : 0 < (a s)^2 := sq_pos_of_pos hs
  exact pos_of_mul_pos_left (by rw [mul_comm]; exact hp.trans_le h) hC.le

theorem load_continuous (E : S → Finset V) (s : S) : Continuous (fun l : V → ℝ => load E l s) := by
  unfold load
  exact continuous_finset_sum _ (fun i _ => continuous_apply i)

theorem bounded_compact (E : S → Finset V) (a : S → ℝ) (C : ℝ) :
    IsCompact (boundedDomain E a C) := by
  unfold boundedDomain
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro s
  exact isClosed_le continuous_const (continuous_const.mul (load_continuous E s))
theorem cost_continuousOn (E : S → Finset V) (a : S → ℝ) (ha : ∀ s, 0 ≤ a s)
    (C : ℝ) (hC : 0 < C) : ContinuousOn (cost E a) (boundedDomain E a C) := by
  unfold cost
  apply ContinuousOn.add
  · exact (continuous_finset_sum _ fun v _ => continuous_apply v).continuousOn
  · apply continuousOn_finset_sum
    intro s _
    by_cases hs : a s = 0
    · simp [hs]
      exact continuousOn_const
    · apply ContinuousOn.div continuousOn_const (load_continuous E s).continuousOn
      intro l hl
      exact (bounded_in_domain E a C hC l hl).2 s (lt_of_le_of_ne (ha s) (Ne.symm hs)) |>.ne'

theorem exists_minimizer (E : S → Finset V) (a : S → ℝ) (ha : ∀ s, 0 ≤ a s)
    (hE : ∀ s, (E s).Nonempty) :
    ∃ l : V → ℝ, Domain E a l ∧ ∀ x, Domain E a x → cost E a l ≤ cost E a x := by
  let one : V → ℝ := fun _ => 1
  let C := cost E a one + 1
  have hone : Domain E a one := domain_one E a hE
  have hC : 0 < C := by dsimp [C]; linarith [cost_nonneg E a one hone]
  have hsub : cost E a one ≤ C := by dsimp [C]; linarith
  have honeB := bounded_of_sublevel E a ha C hC.le one hone hsub
  obtain ⟨l,hl,hmin⟩ := (bounded_compact E a C).exists_isMinOn ⟨one,honeB⟩
    (cost_continuousOn E a ha C hC)
  refine ⟨l,bounded_in_domain E a C hC l hl,?_⟩
  intro x hx
  by_cases hxc : cost E a x ≤ C
  · exact hmin (bounded_of_sublevel E a ha C hC.le x hx hxc)
  · exact (hmin honeB).trans (hsub.trans (le_of_lt (lt_of_not_ge hxc)))

theorem cost_filter (E : S → Finset V) (a : S → ℝ) (ha : ∀ s, 0 ≤ a s) (l : V → ℝ) :
    cost E a l = (∑ v,l v) + ∑ s ∈ Finset.univ.filter (fun s => 0 < a s), (a s)^2 / load E l s := by
  unfold cost
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hp : 0 < a s
  · simp [hp]
  · have hz : a s = 0 := le_antisymm (le_of_not_gt hp) (ha s)
    simp [hz]

end
end QuditWeightsMinimizer
#print axioms QuditWeightsMinimizer.exists_minimizer
#print axioms QuditWeightsMinimizer.cost_filter
