import FarmerJohnson.CKRandomConclusion
import FarmerJohnson.CKExpansionUnion
open Filter Topology
open scoped ENat ContDiff ENNReal
namespace FarmerJohnson.CK
noncomputable section
universe u

def expansionCost (h : ℝ) (n : ℕ) : ℝ :=
  ∑ z : Finset (LiftFiber n) × Finset (LiftFiber n),
    if SmallNeighborhoodPair h z.1 z.2 then
      ∏ e : K4Edge, ((edgeTargetSlice z.1 z.2 e).card.choose (edgeSourceSlice z.1 e).card : ℝ) /
        n.choose (edgeSourceSlice z.1 e).card
    else 0

def FiniteLiftCriterion : Prop :=
  ∀ (S : Type u) [Fintype S], ∃ h : ℝ, 0<h ∧ ∀ M : ℕ, ∃ n : ℕ, 0<n ∧
    (Fintype.card S:ℝ) * expansionCost h n < finiteEventMass (highGirthEvent S n M)

def FrequentGirth : Prop :=
  ∀ (S : Type u) [Fintype S] (M : ℕ), ∃ c : ℝ, 0<c ∧
    ∃ᶠ n : ℕ in atTop, c ≤ finiteEventMass (highGirthEvent S n M)

theorem finiteCriterion_of_frequent (hg : FrequentGirth.{u})
    (he : ∃ h : ℝ, 0<h ∧ Tendsto (expansionCost h) atTop (𝓝 0)) :
    FiniteLiftCriterion.{u} := by
  intro S inst
  obtain ⟨h,hh,hlim⟩ := he
  refine ⟨h,hh,?_⟩
  intro M
  obtain ⟨c,hc,hfreq⟩ := hg S M
  have ht : Tendsto (fun n => (Fintype.card S:ℝ)*expansionCost h n) atTop (𝓝 0) := by
    simpa using hlim.const_mul (Fintype.card S:ℝ)
  obtain ⟨n,hn,hlt,hpos⟩ := (hfreq.and_eventually
    ((ht.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0))).exists
  exact ⟨n,hpos,lt_of_lt_of_le hlt hn⟩

theorem finite_good_lift {S : Type u} [Fintype S] (M n : ℕ) (h : ℝ)
    (hgap : (Fintype.card S:ℝ) * expansionCost h n < finiteEventMass (highGirthEvent S n M)) :
    ∃ P : PermutationLift S n, (M:ℕ∞) < (liftGraph n P).egirth ∧ ∀ x, fiberExpanded P x h := by
  have hsum : ∑ x : S, finiteEventMass (badExpansionEvent S n x h) ≤
      (Fintype.card S:ℝ)*expansionCost h n := by
    calc
      _ ≤ ∑ _x : S, expansionCost h n := by
        apply Finset.sum_le_sum
        intro x _
        rw [badExpansionEvent_mass_eq_stdK4]
        exact stdK4_badExpansion_union_bound h n
      _ = _ := by simp
  obtain ⟨ξ,hg,he⟩ := finiteEventMass_intersection (highGirthEvent S n M)
    (fun x => badExpansionEvent S n x h) (hsum.trans_lt hgap)
  exact ⟨assignmentLift ξ,hg,fun x => not_not.mp (he x)⟩
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricGraphAvailability_of_finite_criterion
    (hrand : FiniteLiftCriterion.{u}) :
    MetricGraphRealizationAvailable X := by
  classical
  intro s hs _ _
  letI : Fintype s := hs.fintype
  obtain ⟨h,hh,hg⟩ := hrand s
  refine ⟨1+h/3,by linarith,?_⟩
  intro a δ B ha hδ hB0 hB
  obtain ⟨ε,hε,hεδ,hS⟩ := finite_metric_separation (S:=s) δ hδ
  let L := δ+2*B
  have hL : 0 ≤ L := by unfold L; linarith
  have hsL (x y : s) : dist x y ≤ L := by
    change dist x.val y.val ≤ L
    unfold L
    linarith [dist_le_norm_add_norm x.val y.val,hB x,hB y]
  obtain ⟨M,hM⟩ := exists_nat_gt ((12*(2*a+2*L)+ε)/ε)
  obtain ⟨n,hn,hgap⟩ := hg M
  obtain ⟨P,hgP,heP⟩ := finite_good_lift M n h hgap
  have hconn := lift_preconnected_of_fiber_expansion P h hh heP
  have hw := liftWeight_ge (n:=n) δ ε hεδ hS
  have hfourP := lift_ball_four P δ ε hε hw hconn M hgP.le (2*a) L (by linarith) hL
    (lift_edge_upper P δ L (by unfold L; linarith) hsL) ((div_lt_iff₀ hε).mp hM)
  have htrees := liftRealization_localTree_of_fourPoint P δ ε hε hw hconn a ha.le hfourP
  let lab (x : s) : X := x.val
  have hl : LipschitzWith 1 lab := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact le_rfl
  refine ⟨LiftRealization P δ,liftRealizationMetric P δ ε hε hw hconn,
    liftRealization_compact P δ ε hε hw hconn,?_⟩
  exact lift_metricGraphRealization P δ ε h a B hε hw hconn lab hl hB hδ.le hn heP htrees

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteCriterion_of_frequent
#print axioms FarmerJohnson.CK.finite_good_lift
#print axioms FarmerJohnson.CK.metricGraphAvailability_of_finite_criterion
