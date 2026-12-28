import FarmerJohnson.CKGoodIncoming
import FarmerJohnson.CKRelativeGirth
namespace FarmerJohnson.CK
noncomputable section
attribute [local instance] Classical.propDecidable
variable (S : Type*) [Fintype S]
def girthFactor (m : ℕ) : ℕ :=
  Fintype.card (OrientedBaseEdge S)*Fintype.card (LiftBase S)^(m+1)
def girthFraction (m : ℕ) : ℝ :=
  1/(2*(1+2*(girthFactor S m:ℝ))^(4*girthFactor S m))
theorem girthFraction_pos (m : ℕ) : 0 < girthFraction S m := by
  unfold girthFraction
  positivity

theorem rel_eq {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) [f : Fintype {x // P x}] :
    relativeEventMass P Q = finiteEventMass (fun x : {x // P x} => Q x.val) := by
  unfold relativeEventMass
  have hh : (Fintype.ofFinite {x // P x}) = f := Subsingleton.elim _ _
  simp only [hh]

theorem change_pred {A : Type*} {P : A → Prop} {s : Finset A}
    {d1 d2 : DecidablePred P} {b : ℝ}
    (h : ((@Finset.filter A P d1 s).card:ℝ) ≤ b) :
    ((@Finset.filter A P d2 s).card:ℝ) ≤ b := by
  have H : d1 = d2 := Subsingleton.elim _ _
  subst d2
  exact h

theorem generic_ratio {Ω L : Type*} [Fintype Ω] [Fintype L] [Nonempty Ω]
    (bad : Ω → ℕ) (f : Ω → L → Ω) (valid : Ω → L → Prop) (n C : ℕ) (hn' : (0:ℝ)<n)
    (hdec : ∀ x l, valid x l → bad (f x l)<bad x)
    (hout : ∀ x, (n:ℝ)/2*(bad x:ℝ)≤((Finset.univ.filter (valid x)).card:ℝ))
    (hin : ∀ y, ((Finset.univ.filter (fun p : Ω×L => valid p.1 p.2 ∧ f p.1 p.2=y)).card:ℝ)≤(C:ℝ)*n) :
    1/(2*(1+2*(C:ℝ))^(4*C)) ≤ finiteEventMass (fun x => bad x=0) := by
  have hdiv : (C:ℝ)*n/((n:ℝ)/2) = 2*(C:ℝ) := by field_simp; ring
  have hr : (C:ℝ)*n/((n:ℝ)/2) ≤ (((4*C:ℕ):ℝ)+1)/2 := by
    rw [hdiv]
    push_cast
    linarith
  have H := switching_zero_mass_of_labels bad f valid ((n:ℝ)/2) ((C:ℝ)*n)
    (by positivity) (by positivity) hdec hout hin (4*C) hr
  rwa [hdiv] at H

theorem generic_rel {A L : Type*} [Fintype A] [Fintype L] (P Q : A → Prop)
    [Nonempty {x // P x}]
    (bad : {x // P x} → ℕ) (f : {x // P x} → L → {x // P x}) (valid : {x // P x} → L → Prop)
    (n C : ℕ) (hn : (0:ℝ)<n)
    (hdec : ∀ x l, valid x l → bad (f x l)<bad x)
    (hout : ∀ x, (n:ℝ)/2*(bad x:ℝ)≤((Finset.univ.filter (valid x)).card:ℝ))
    (hin : ∀ y, ((Finset.univ.filter (fun p : {x // P x} × L => valid p.1 p.2 ∧ f p.1 p.2=y)).card:ℝ)≤(C:ℝ)*n)
    (hz : ∀ x, bad x = 0 → Q x.val) :
    1/(2*(1+2*(C:ℝ))^(4*C)) ≤ relativeEventMass P Q := by
  refine le_trans ?_ (le_of_eq (rel_eq P Q).symm)
  exact (generic_ratio bad f valid n C hn hdec hout (fun y => change_pred (hin y))).trans
    (finiteEventMass_mono (fun x => bad x = 0) (fun x => Q x.val) hz)

theorem out_bound (n m : ℕ) (hbig : 8*Fintype.card (LiftBase S)^(m+1) ≤ n) (x : GoodLift S n m) : (n:ℝ)/2*(levelBad x:ℝ) ≤
      ((Finset.univ.filter (admissibleTag x)).card:ℝ) := by
    let D := Fintype.card (LiftBase S)^(m+1)
    have H : n ≤ 2*(n-4*D) := by change 8*D ≤ n at hbig; omega
    have H' : (n:ℝ) ≤ 2*((n-4*D:ℕ):ℝ) := by exact_mod_cast H
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (show (n:ℝ)/2 ≤ ((n-4*D:ℕ):ℝ) by linarith)
      (Nat.cast_nonneg (levelBad x))) ?_
    exact_mod_cast admissible_count x

theorem in_bound (n m : ℕ) (y : GoodLift S n m) :
      ((Finset.univ.filter (fun p : GoodLift S n m × SwapTag S n =>
        admissibleTag p.1 p.2 ∧ swapGood p.1 p.2=y)).card:ℝ) ≤ (girthFactor S m:ℝ)*n := by
    let C := girthFactor S m
    have H := admissible_incoming y
    have heq : Fintype.card (Slot S n)*Fintype.card (LiftBase S)^(m+1) = C*n := by
      unfold Slot C girthFactor
      rw [Fintype.card_prod,Fintype.card_fin]
      ring
    rw [heq] at H
    exact_mod_cast H

set_option maxHeartbeats 120000 in
theorem relative_girth (n m : ℕ) [Nonempty (GoodLift S n m)]
    (hn : 0<n) (hbig : 8*Fintype.card (LiftBase S)^(m+1) ≤ n) :
    girthFraction S m ≤ relativeHighGirthMass S n m := by
  let C := girthFactor S m
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  change 1/(2*(1+2*(C:ℝ))^(4*C)) ≤ relativeEventMass (highGirthEvent S n m) (highGirthEvent S n (m+1))
  refine generic_rel (highGirthEvent S n m) (highGirthEvent S n (m+1)) (levelBad (S:=S) (n:=n) (m:=m))
    swapGood admissibleTag n C hn' swapGood_decreases (out_bound S n m hbig) (fun y => change_pred (in_bound S n m y)) ?_
  intro x hx
  exact highGirth_of_zero_slots x.val (m+1) hx
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.rel_eq
#print axioms FarmerJohnson.CK.girthFraction_pos
#print axioms FarmerJohnson.CK.relative_girth

#print axioms FarmerJohnson.CK.generic_ratio

#print axioms FarmerJohnson.CK.out_bound
#print axioms FarmerJohnson.CK.in_bound

#print axioms FarmerJohnson.CK.generic_rel

#print axioms FarmerJohnson.CK.change_pred
