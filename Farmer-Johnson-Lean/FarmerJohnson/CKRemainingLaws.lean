import FarmerJohnson.CKLiftRealizationBridge
import FarmerJohnson.CKPublishedFailure
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section
universe u

def RandomLiftLaws : Prop :=
  ∀ (S : Type u) [Fintype S], ∃ h : ℝ, 0<h ∧
    (∀ m : ℕ, ∃ c : ℝ, 0<c ∧
      Tendsto (fun n : ℕ => finiteEventMass (highGirthEvent S n m)) atTop (𝓝 c)) ∧
    (∀ x : S, Tendsto (fun n : ℕ => finiteEventMass (badExpansionEvent S n x h)) atTop (𝓝 0))

def LiftLocalTreeLaw : Prop :=
  ∀ (S : Type u) [Fintype S] [MetricSpace S] (n : ℕ)
    (P : PermutationLift S n) (δ ε a : ℝ) (he : 0<ε)
    (hw : ∀ v w : LiftVertex S n, ε ≤ liftWeight δ v w)
    (hc : (liftGraph n P).Preconnected), 0<a →
    (∀ v : LiftVertex S n, ∀ p : (liftGraph n P).Walk v v,
      p.IsCycle → 4*a < walkWeight (liftWeight δ) p) →
    letI := liftRealizationMetric P δ ε he hw hc
    ∀ g : LiftRealization P δ, MetricTreeAxioms (Metric.closedBall g a)

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricGraphAvailability_of_remaining_laws
    (hrand : RandomLiftLaws.{u}) (htree : LiftLocalTreeLaw.{u}) :
    MetricGraphRealizationAvailable X := by
  classical
  intro s hs _ _
  letI : Fintype s := hs.fintype
  obtain ⟨h,hh,hg,hexp⟩ := hrand s
  refine ⟨1+h/3,by linarith,?_⟩
  intro a δ B ha hδ _ hB
  obtain ⟨n,hn,P,hc,he,⟨ε,hε,hw⟩,hcyl⟩ :=
    weighted_lift_of_event_limits (S:=s) δ (4*a) h hδ hh hg hexp
  have htrees := htree s n P δ ε a hε hw hc ha hcyl
  let lab (x : s) : X := x.val
  have hl : LipschitzWith 1 lab := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    exact le_rfl
  refine ⟨LiftRealization P δ,liftRealizationMetric P δ ε hε hw hc,
    liftRealization_compact P δ ε hε hw hc,?_⟩
  exact lift_metricGraphRealization P δ ε h a B hε hw hc lab hl hB hδ.le hn he htrees

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.metricGraphAvailability_of_remaining_laws
