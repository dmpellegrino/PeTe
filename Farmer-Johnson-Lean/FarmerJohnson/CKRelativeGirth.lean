import FarmerJohnson.CKFiniteCriterion
import FarmerJohnson.CKHypergeometric
import FarmerJohnson.CKSwitchLabels

/-! Multiplication of uniform finite masses and induction over the
girth threshold. A relative mass estimate among configurations
already having no shorter cycles gives an absolute positive mass. -/
open Filter Topology
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
universe u
variable {Ω : Type*} [Fintype Ω]

def relativeEventMass (P Q : Ω→Prop) : ℝ := by
  classical
  letI : Fintype {x : Ω // P x} := Fintype.ofFinite _
  exact finiteEventMass (fun x : {x : Ω // P x} => Q x.val)

theorem finiteEventMass_mul_relative (P Q : Ω→Prop) (hQP : ∀ x, Q x→P x) :
    finiteEventMass P * relativeEventMass P Q = finiteEventMass Q := by
  classical
  unfold relativeEventMass
  letI : Fintype {x : Ω // P x} := Fintype.ofFinite _
  letI : Fintype {x : Ω // Q x} := Fintype.ofFinite _
  letI : Fintype {x : {x : Ω // P x} // Q x.val} := Fintype.ofFinite _
  let e : {x : {x : Ω // P x} // Q x.val} ≃ {x : Ω // Q x} :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,hQP y.val y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [finiteEventMass_card_subtype P,finiteEventMass_card_subtype (fun x : {x : Ω // P x} => Q x.val),
    finiteEventMass_card_subtype Q,Fintype.card_congr e]
  by_cases hc : Fintype.card {x : Ω // P x}=0
  · have hQ : Fintype.card {x : Ω // Q x}=0 := by
      have H := Fintype.card_subtype_mono Q P hQP
      omega
    simp [hc,hQ]
  · have hP : (Fintype.card {x : Ω // P x}:ℝ)≠0 := by exact_mod_cast hc
    have hΩ : Fintype.card Ω≠0 := by
      have H := Fintype.card_subtype_le P
      omega
    have hΩR : (Fintype.card Ω:ℝ)≠0 := by exact_mod_cast hΩ
    field_simp
    ring

def relativeHighGirthMass (S : Type u) [Fintype S] (n m : ℕ) : ℝ :=
  relativeEventMass (highGirthEvent S n m) (highGirthEvent S n (m+1))

def RelativeGirthLower : Prop :=
  ∀ (S : Type u) [Fintype S] (m : ℕ), ∃ c : ℝ, 0<c ∧
    ∀ᶠ n : ℕ in atTop, c ≤ relativeHighGirthMass S n m

theorem highGirth_mass_succ (S : Type u) [Fintype S] (n m : ℕ) :
    finiteEventMass (highGirthEvent S n m) * relativeHighGirthMass S n m =
      finiteEventMass (highGirthEvent S n (m+1)) := by
  unfold relativeHighGirthMass
  apply finiteEventMass_mul_relative
  intro ξ h
  unfold highGirthEvent at *
  exact (show (m:ℕ∞) ≤ ((m+1:ℕ):ℕ∞) by exact_mod_cast Nat.le_succ m).trans_lt h

theorem highGirth_mass_zero (S : Type u) [Fintype S] (n : ℕ) :
    finiteEventMass (highGirthEvent S n 0) = 1 := by
  classical
  have hall : ∀ ξ : LiftAssignments S n, highGirthEvent S n 0 ξ := by
    intro ξ
    change (0:ℕ∞)<(liftGraph n (assignmentLift ξ)).egirth
    exact (by decide : (0:ℕ∞)<3).trans_le SimpleGraph.three_le_egirth
  unfold finiteEventMass
  have hcard : ((Finset.univ.filter (highGirthEvent S n 0)).card:ℝ) = Fintype.card (LiftAssignments S n) := by
    rw [Finset.filter_true_of_mem (fun ξ _ => hall ξ),Finset.card_univ]
  rw [hcard]
  exact div_self (by positivity)

theorem eventuallyGirth_of_relative (h : RelativeGirthLower.{u})
    (S : Type u) [Fintype S] (M : ℕ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, c≤finiteEventMass (highGirthEvent S n M) := by
  induction M with
  | zero =>
    refine ⟨1,by norm_num,Filter.Eventually.of_forall (fun n => ?_)⟩
    rw [highGirth_mass_zero]
  | succ m ih =>
    obtain ⟨c,hc,hprev⟩ := ih
    obtain ⟨d,hd,hnext⟩ := h S m
    refine ⟨c*d,mul_pos hc hd,?_⟩
    filter_upwards [hprev,hnext] with n hnprev hnnext
    rw [← highGirth_mass_succ S n m]
    exact mul_le_mul hnprev hnnext hd.le ((finiteEventMass_nonneg _))

theorem frequentGirth_of_relative (h : RelativeGirthLower.{u}) : FrequentGirth.{u} := by
  intro S inst M
  obtain ⟨c,hc,he⟩ := eventuallyGirth_of_relative h S M
  exact ⟨c,hc,he.frequently⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_mul_relative
#print axioms FarmerJohnson.CK.highGirth_mass_succ
#print axioms FarmerJohnson.CK.highGirth_mass_zero
#print axioms FarmerJohnson.CK.eventuallyGirth_of_relative
#print axioms FarmerJohnson.CK.frequentGirth_of_relative
