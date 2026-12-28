import FarmerJohnson.MeasuredL1Retract
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Order.WellFounded

/-! Without any sigma-finiteness assumption, infinite dimensional scalar L₁
has a countable disjoint family of measurable sets of positive finite measure.
The argument uses well-founded descent on measurable remainders. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace FarmerJohnson.DR
open Summing
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def GoodMeasureSet (S : Set Ω) : Prop := MeasurableSet S ∧ μ S ≠ 0 ∧ μ S ≠ ⊤

def HasDisjointGoodSequence : Prop :=
  ∃ E : ℕ → Set Ω, (∀ j, GoodMeasureSet μ (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j))

def GoodDescent (T S : Set Ω) : Prop :=
  T ⊆ S ∧ ∃ E, GoodMeasureSet μ E ∧ E ⊆ S \ T

theorem goodDescent_wellFounded (h : ¬ HasDisjointGoodSequence μ) :
    WellFounded (GoodDescent μ) := by
  classical
  rw [WellFounded.wellFounded_iff_no_descending_seq]
  constructor
  rintro ⟨f,hf⟩
  have hanti : Antitone f := antitone_nat_of_succ_le (fun n => (hf n).1)
  choose E hE hsub using fun n => (hf n).2
  apply h
  refine ⟨E,hE,?_⟩
  have forward : ∀ ⦃i j : ℕ⦄, i < j → Disjoint (E i) (E j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hi hj
    exact (hsub i hi).2 (hanti (Nat.succ_le_iff.mpr hij) (hsub j hj).1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hh|hh
  · exact forward hh
  · exact (forward hh).symm

theorem measure_ne_top_of_subset {S T : Set Ω} (h : S ⊆ T) (hf : μ T ≠ ⊤) :
    μ S ≠ ⊤ := ne_of_lt ((measure_mono h).trans_lt (lt_top_iff_ne_top.mpr hf))

theorem indicator_null {B : Set Ω} (hb : MeasurableSet B) (h0 : μ B = 0)
    (hf : μ B ≠ ⊤) (c : ℝ) :
    indicatorConstLp 1 hb hf c = (0 : MeasureL1 μ) := by
  apply norm_eq_zero.mp
  rw [norm_indicatorConstLp (by norm_num : (1:ENNReal)≠0) (by norm_num : (1:ENNReal)≠⊤)]
  simp [measureReal_def,h0]

theorem indicator_eq_of_two_null_diffs {A B : Set Ω} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hfa : μ A ≠ ⊤) (hfb : μ B ≠ ⊤)
    (h1 : μ (A \ B) = 0) (h2 : μ (B \ A) = 0) (c : ℝ) :
    indicatorConstLp 1 ha hfa c = (indicatorConstLp 1 hb hfb c : MeasureL1 μ) := by
  apply Lp.ext
  refine indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
  have h : A =ᵐ[μ] B := ae_eq_set.mpr ⟨h1,h2⟩
  filter_upwards [h] with x hx
  by_cases hxa : x ∈ A
  · rw [Set.indicator_of_mem hxa,Set.indicator_of_mem (show x ∈ B from hx.mp hxa)]
  · rw [Set.indicator_of_not_mem hxa,Set.indicator_of_not_mem (show x ∉ B from fun hxb => hxa (hx.mpr hxb))]

theorem indicator_smul_one {A : Set Ω} (ha : MeasurableSet A) (hfa : μ A ≠ ⊤)
    (c : ℝ) :
    indicatorConstLp 1 ha hfa c = c • (indicatorConstLp 1 ha hfa 1 : MeasureL1 μ) := by
  apply Lp.ext
  refine indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
  filter_upwards [indicatorConstLp_coeFn (p:=1) (hs:=ha) (hμs:=hfa) (c:=(1:ℝ))] with x hx
  simp only [Pi.smul_apply,hx]
  by_cases hxa : x ∈ A <;> simp [hxa]

def IndicatorsSpan (S : Set Ω) (t : Finset (MeasureL1 μ)) : Prop :=
  ∀ (B : Set Ω) (hb : MeasurableSet B) (hf : μ B ≠ ⊤), B ⊆ S →
    ∀ c : ℝ, indicatorConstLp 1 hb hf c ∈ Submodule.span ℝ (↑t : Set (MeasureL1 μ))

theorem finite_span_of_no_two (S : Set Ω)
    (h : ¬ ∃ A B, GoodMeasureSet μ A ∧ GoodMeasureSet μ B ∧
            A ⊆ S ∧ B ⊆ S ∧ Disjoint A B) :
    ∃ t, IndicatorsSpan μ S t := by
  classical
  by_cases hex : ∃ A, GoodMeasureSet μ A ∧ A ⊆ S
  · obtain ⟨A,ha,has⟩ := hex
    refine ⟨{indicatorConstLp 1 ha.1 ha.2.2 1}, ?_⟩
    intro B hb hfb hbs c
    by_cases h0 : μ B = 0
    · rw [indicator_null μ hb h0 hfb]
      exact Submodule.zero_mem _
    have h1 : μ (A \ B) = 0 := by
      by_contra hn
      exact h ⟨A \ B, B, ⟨ha.1.diff hb,hn,measure_ne_top_of_subset μ diff_subset ha.2.2⟩,
        ⟨hb,h0,hfb⟩,diff_subset.trans has,hbs,disjoint_sdiff_left⟩
    have h2 : μ (B \ A) = 0 := by
      by_contra hn
      exact h ⟨B \ A,A,⟨hb.diff ha.1,hn,measure_ne_top_of_subset μ diff_subset hfb⟩,
        ha,diff_subset.trans hbs,has,disjoint_sdiff_left⟩
    have heq : (indicatorConstLp 1 hb hfb c : MeasureL1 μ) =
        c • indicatorConstLp 1 ha.1 ha.2.2 1 :=
      (indicator_eq_of_two_null_diffs μ hb ha.1 hfb ha.2.2 h2 h1 c).trans
        (indicator_smul_one μ ha.1 ha.2.2 c)
    have hm : (indicatorConstLp 1 ha.1 ha.2.2 1 : MeasureL1 μ) ∈
        (↑({indicatorConstLp 1 ha.1 ha.2.2 1} : Finset (MeasureL1 μ)) : Set (MeasureL1 μ)) :=
      Finset.mem_coe.mpr (Finset.mem_singleton_self _)
    have hm' : c • (indicatorConstLp 1 ha.1 ha.2.2 1 : MeasureL1 μ) ∈
        Submodule.span ℝ (↑({indicatorConstLp 1 ha.1 ha.2.2 1} :
          Finset (MeasureL1 μ)) : Set (MeasureL1 μ)) :=
      Submodule.smul_mem (Submodule.span ℝ _) c (Submodule.subset_span hm)
    exact heq.symm ▸ hm' 
  · refine ⟨∅, ?_⟩
    intro B hb hfb hbs c
    have h0 : μ B = 0 :=
      Classical.byContradiction (fun hn => hex ⟨B,⟨hb,hn,hfb⟩,hbs⟩)
    rw [indicator_null μ hb h0 hfb]
    exact Submodule.zero_mem _

theorem finite_span_of_no_disjoint_good_sequence (h : ¬ HasDisjointGoodSequence μ)
    (S : Set Ω) (hS : MeasurableSet S) : ∃ t, IndicatorsSpan μ S t := by
  classical
  induction S using (goodDescent_wellFounded μ h).induction with
  | h S ih =>
    by_cases htwo : ∃ A B, GoodMeasureSet μ A ∧ GoodMeasureSet μ B ∧
        A ⊆ S ∧ B ⊆ S ∧ Disjoint A B
    · obtain ⟨A,B,ha,hb,has,hbs,hab⟩ := htwo
      have hdescA : GoodDescent μ A S := ⟨has,B,hb,fun x hx =>
        ⟨hbs hx,fun hxa => Set.disjoint_left.mp hab hxa hx⟩⟩
      have hdescD : GoodDescent μ (S \ A) S := ⟨diff_subset,A,ha,fun x hx =>
        ⟨has hx,fun hd => hd.2 hx⟩⟩
      obtain ⟨tA,htA⟩ := ih A hdescA ha.1
      obtain ⟨tD,htD⟩ := ih (S \ A) hdescD (hS.diff ha.1)
      refine ⟨tA ∪ tD, ?_⟩
      intro C hc hfc hcs c
      have hci := measure_ne_top_of_subset μ (inter_subset_left : C ∩ A ⊆ C) hfc
      have hcd := measure_ne_top_of_subset μ (diff_subset : C \ A ⊆ C) hfc
      have hi := htA (C ∩ A) (hc.inter ha.1) hci inter_subset_right c
      have hd := htD (C \ A) (hc.diff ha.1) hcd (diff_subset_diff_left hcs) c
      have hsplit : (C ∩ A) ∪ (C \ A) = C := inter_union_diff _ _
      have hsplit' : (indicatorConstLp 1 hc hfc c : MeasureL1 μ) =
          indicatorConstLp 1 (hc.inter ha.1) hci c + indicatorConstLp 1 (hc.diff ha.1) hcd c := by
        rw [← indicatorConstLp_disjoint_union _ _ _ _ (by
          exact Set.disjoint_left.mpr (fun x hx hy => hy.2 hx.2)) c]
        congr 1
        exact hsplit.symm
      rw [hsplit']
      apply Submodule.add_mem
      · exact Submodule.span_mono (by exact_mod_cast Finset.subset_union_left) hi
      · exact Submodule.span_mono (by exact_mod_cast Finset.subset_union_right) hd
    · exact finite_span_of_no_two μ S htwo

theorem measureL1_finiteDimensional_of_no_disjoint_good (h : ¬ HasDisjointGoodSequence μ) :
    FiniteDimensional ℝ (MeasureL1 μ) := by
  obtain ⟨t,ht⟩ := finite_span_of_no_disjoint_good_sequence μ h univ MeasurableSet.univ
  let V := Submodule.span ℝ (↑t : Set (MeasureL1 μ))
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ t.finite_toSet
  have hall : ∀ f : MeasureL1 μ, f ∈ V := by
    apply Lp.induction (by norm_num : (1:ENNReal) ≠ ⊤) (fun f => f ∈ V)
    · intro c B hb hf
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact ht B hb hf.ne (subset_univ _) c
    · intro f g hf hg _ h1 h2
      exact Submodule.add_mem _ h1 h2
    · exact V.closed_of_finiteDimensional
  exact FiniteDimensional.of_surjective V.subtype (by
    intro x
    exact ⟨⟨x,hall x⟩,rfl⟩)

theorem exists_disjoint_good_of_infinite_dimensional
    (h : ¬ FiniteDimensional ℝ (MeasureL1 μ)) : HasDisjointGoodSequence μ := by
  by_contra hn
  exact h (measureL1_finiteDimensional_of_no_disjoint_good μ hn)

theorem exists_infinite_measuredL1_smooth_failure {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (hX : ¬ FiniteDimensional ℝ (MeasureL1 μ))
    (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ F : MeasureL1 μ → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  obtain ⟨E,hE,hdis⟩ := exists_disjoint_good_of_infinite_dimensional μ hX
  exact exists_measuredL1_smooth_failure μ E (fun j => (hE j).1)
    (fun j => (hE j).2.2) (fun j => (hE j).2.1) hdis hY

#print axioms FarmerJohnson.DR.goodDescent_wellFounded
#print axioms FarmerJohnson.DR.measure_ne_top_of_subset
#print axioms FarmerJohnson.DR.indicator_null
#print axioms FarmerJohnson.DR.indicator_eq_of_two_null_diffs
#print axioms FarmerJohnson.DR.indicator_smul_one
#print axioms FarmerJohnson.DR.finite_span_of_no_two
#print axioms FarmerJohnson.DR.finite_span_of_no_disjoint_good_sequence
#print axioms FarmerJohnson.DR.measureL1_finiteDimensional_of_no_disjoint_good
#print axioms FarmerJohnson.DR.exists_disjoint_good_of_infinite_dimensional
#print axioms FarmerJohnson.DR.exists_infinite_measuredL1_smooth_failure
end FarmerJohnson.DR
