import FarmerJohnson.CKLiftGeodesic
open Filter Topology
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
universe u

/-- The only remaining metric input: sufficiently high combinatorial
girth gives local four-point inequalities in the concrete realization.
The threshold may depend on the lower bound on edge lengths and the radius. -/
def LiftFourPointLaw : Prop :=
  ∀ a ε : ℝ, 0<a → 0<ε → ∃ M : ℕ,
    ∀ (S : Type u) [Fintype S] [MetricSpace S] (n : ℕ)
      (P : PermutationLift S n) (δ : ℝ)
      (he : 0<ε) (hw : ∀ v w : LiftVertex S n, ε ≤ liftWeight δ v w)
      (hc : (liftGraph n P).Preconnected),
      (M:ℕ∞) < (liftGraph n P).egirth →
      letI := liftRealizationMetric P δ ε he hw hc
      ∀ b : LiftRealization P δ, BallFourPoint b (2*a)

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricGraphAvailability_of_liftFourPoint
    (hrand : RandomLiftLaws.{u}) (hfour : LiftFourPointLaw.{u}) :
    MetricGraphRealizationAvailable X := by
  classical
  intro s hs _ _
  letI : Fintype s := hs.fintype
  obtain ⟨h,hh,hg,hexp⟩ := hrand s
  refine ⟨1+h/3,by linarith,?_⟩
  intro a δ B ha hδ _ hB
  obtain ⟨ε,hε,hεδ,hS⟩ := finite_metric_separation (S:=s) δ hδ
  obtain ⟨M,hM⟩ := hfour a ε ha hε
  obtain ⟨c,hc,hgc⟩ := hg M
  obtain ⟨n,hn,P,hgP,heP⟩ := large_girth_expanding_lift_of_event_limits M h c hc hgc hexp
  have hconn := lift_preconnected_of_fiber_expansion P h hh heP
  have hw := liftWeight_ge (n:=n) δ ε hεδ hS
  have hfourP := hM s n P δ hε hw hconn hgP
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
#print axioms FarmerJohnson.CK.metricGraphAvailability_of_liftFourPoint
