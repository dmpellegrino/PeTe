import FarmerJohnson.CKSwitchCriterion
import FarmerJohnson.CKBoxCover
import FarmerJohnson.CKVerticalLaw
open Filter Topology
open scoped ENat ContDiff ENNReal
namespace FarmerJohnson.CK
noncomputable section
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricGraphAvailability_of_frequent_girth
    (hfreq : FrequentGirth.{u}) (hex : K4ExpansionLimit) :
    MetricGraphRealizationAvailable X := by
  classical
  intro s hs _ _
  letI : Fintype s := hs.fintype
  obtain ⟨h,hh,hexp⟩ := hex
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
  obtain ⟨c,hc,hgc⟩ := hfreq s M
  have H : Tendsto (fun n : ℕ => ∑ x : s, finiteEventMass (badExpansionEvent s n x h))
      atTop (𝓝 0) := by
    simp_rw [badExpansionEvent_mass_eq_stdK4]
    simpa using hexp.const_mul (Fintype.card s:ℝ)
  obtain ⟨n,hg,hlt,hn⟩ := (hgc.and_eventually
    ((H.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 0))).exists
  obtain ⟨ξ,hgP,hbad⟩ := finiteEventMass_intersection (highGirthEvent s n M)
    (fun x => badExpansionEvent s n x h) (lt_of_lt_of_le hlt hg)
  let P := assignmentLift ξ
  have heP : ∀ x : s, fiberExpanded P x h := fun x => not_not.mp (hbad x)
  change (M:ℕ∞) < (liftGraph n P).egirth at hgP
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
#print axioms FarmerJohnson.CK.metricGraphAvailability_of_frequent_girth
