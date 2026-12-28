import FarmerJohnson.CKLiftBall
import FarmerJohnson.CKVerticalLaw
open Filter Topology
open scoped ENat ContDiff ENNReal
namespace FarmerJohnson.CK
noncomputable section
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricGraphAvailability_of_random_lifts
    (hrand : RandomLiftLaws.{u}) :
    MetricGraphRealizationAvailable X := by
  classical
  intro s hs _ _
  letI : Fintype s := hs.fintype
  obtain ⟨h,hh,hg,hexp⟩ := hrand s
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
  obtain ⟨c,hc,hgc⟩ := hg M
  obtain ⟨n,hn,P,hgP,heP⟩ := large_girth_expanding_lift_of_event_limits M h c hc hgc hexp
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

def HighGirthLimit : Prop :=
  ∀ (S : Type u) [Fintype S], ∀ m : ℕ, ∃ c : ℝ, 0<c ∧
    Tendsto (fun n : ℕ => finiteEventMass (highGirthEvent S n m)) atTop (𝓝 c)

def K4ExpansionLimit : Prop :=
  ∃ h : ℝ, 0<h ∧ Tendsto (fun n : ℕ =>
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ h)) atTop (𝓝 0)

theorem random_laws_of_two_limits (hg : HighGirthLimit.{u}) (he : K4ExpansionLimit) :
    RandomLiftLaws.{u} := by
  intro S inst
  obtain ⟨h,hh,hl⟩ := he
  refine ⟨h,hh,hg S,?_⟩
  intro x
  simp_rw [badExpansionEvent_mass_eq_stdK4 x]
  exact hl

theorem ck_failure_of_two_limits [CompleteSpace X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (hg : HighGirthLimit.{u}) (he : K4ExpansionLimit) (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  exists_ck_smooth_all_failure_of_metric_graphs_infiniteDimensional
    (metricGraphAvailability_of_random_lifts (random_laws_of_two_limits hg he)) hX
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.metricGraphAvailability_of_random_lifts
#print axioms FarmerJohnson.CK.random_laws_of_two_limits
#print axioms FarmerJohnson.CK.ck_failure_of_two_limits
