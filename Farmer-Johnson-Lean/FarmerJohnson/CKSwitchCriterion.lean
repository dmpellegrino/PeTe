import FarmerJohnson.CKSwitchingMass
import FarmerJohnson.CKProfileCriterion
open Filter Topology
open scoped ENNReal ContDiff
namespace FarmerJohnson.CK
noncomputable section
universe u

def SwitchCertificate (S : Type u) [Fintype S] (M n K : ℕ) (a b : ℝ) : Prop :=
  ∃ (bad : LiftAssignments S n → ℕ) (W : LiftAssignments S n → LiftAssignments S n → ℝ),
    (∀ x, bad x = 0 → highGirthEvent S n M x) ∧
    (∀ x y, 0 ≤ W x y) ∧
    (∀ k<K, ∀ x, bad x=k+1 → a ≤ ∑ y ∈ badSublevel bad k, W x y) ∧
    (∀ y, ∑ x, W x y ≤ b) ∧
    (∑ x, (bad x : ℝ)) ≤ ((K:ℝ)+1)*(Fintype.card (LiftAssignments S n):ℝ)/2

def SwitchBounds : Prop :=
  ∀ (S : Type u) [Fintype S] (M : ℕ), ∃ (K : ℕ) (a b : ℝ), 0<a ∧ 0≤b ∧
    ∃ᶠ n : ℕ in atTop, SwitchCertificate S M n K a b

theorem frequentGirth_of_switches (hs : SwitchBounds.{u}) : FrequentGirth.{u} := by
  intro S inst M
  obtain ⟨K,a,b,ha,hb,hfreq⟩ := hs S M
  refine ⟨1/(2*(1+b/a)^K),by positivity,?_⟩
  apply hfreq.mono
  intro n hn
  obtain ⟨bad,W,hzero,hW,hout,hin,hE⟩ := hn
  exact (switching_zero_mass bad W a b ha hb hW K hout hin hE).trans
    (finiteEventMass_mono _ _ hzero)

theorem ck_failure_of_switches_and_profiles {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
    (hs : SwitchBounds.{u}) (h : ℝ) (hh : 0<h) (hp : ProfileEstimate h)
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → Summing.piLExtended F p = ⊤ :=
  ck_failure_of_profile_estimate (frequentGirth_of_switches hs) h hh hp hX
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.frequentGirth_of_switches
#print axioms FarmerJohnson.CK.ck_failure_of_switches_and_profiles
