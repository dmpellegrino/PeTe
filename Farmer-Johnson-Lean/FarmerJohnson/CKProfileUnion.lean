import FarmerJohnson.CKProfileCounting

/-! The finite bad-expansion union bound expressed wholly in integer
slice-size profiles; no random graph object appears on the right. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {n : ℕ}

def profileSizeA (p : LiftProfile n) : ℕ := ∑ i, (p i).1.val
def profileSizeB (p : LiftProfile n) : ℕ := ∑ i, (p i).2.val

def ProfileCondition (h : ℝ) (p : LiftProfile n) : Prop :=
  0 < profileSizeA p ∧ 2 * profileSizeA p ≤ 4*n ∧
    (profileSizeB p : ℝ) < (1+h)*profileSizeA p ∧
    ∀ i j : Fin 4, (p i).1.val ≤ (p j).2.val

instance (h : ℝ) (p : LiftProfile n) : Decidable (ProfileCondition h p) :=
  Classical.propDecidable _

def profileForward (p : LiftProfile n) (e : K4Edge) : Prop :=
  (p e.val.2).1.val ≤ (p e.val.1).1.val
instance (p : LiftProfile n) (e : K4Edge) : Decidable (profileForward p e) :=
  inferInstanceAs (Decidable (_ ≤ _))

def profileSource (p : LiftProfile n) (e : K4Edge) : ℕ :=
  if profileForward p e then (p e.val.1).1.val else (p e.val.2).1.val

def profileTarget (p : LiftProfile n) (e : K4Edge) : ℕ :=
  if profileForward p e then (p e.val.2).2.val else (p e.val.1).2.val

def profileWeight (p : LiftProfile n) : ℝ :=
  ∏ e : K4Edge, ((profileTarget p e).choose (profileSource p e) : ℝ) /
    n.choose (profileSource p e)

theorem profileSizeA_liftProfile (z : NestedLiftPair n) :
    profileSizeA (liftProfile z) = z.val.1.card :=
  liftSlice_card_sum _

theorem profileSizeB_liftProfile (z : NestedLiftPair n) :
    profileSizeB (liftProfile z) = z.val.2.card :=
  liftSlice_card_sum _

theorem profileCondition_liftProfile (h : ℝ) (z : NestedLiftPair n) :
    ProfileCondition h (liftProfile z) ↔ BalancedNeighborhoodPair h z.val.1 z.val.2 := by
  unfold ProfileCondition BalancedNeighborhoodPair SmallNeighborhoodPair
  rw [profileSizeA_liftProfile,profileSizeB_liftProfile,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  simp only [Finset.card_pos,z.property,true_and,liftProfile,sliceCountFin]
  tauto

theorem profileWeight_liftProfile (z : NestedLiftPair n) :
    profileWeight (liftProfile z) = witnessPairWeight z.val.1 z.val.2 := by
  unfold profileWeight witnessPairWeight
  apply Finset.prod_congr rfl
  intro e _
  unfold profileTarget profileSource edgeTargetSlice edgeSourceSlice profileForward selectForward liftProfile sliceCountFin
  dsimp
  split <;> simp_all

theorem sum_liftProfile (F : LiftProfile n → ℝ) :
    ∑ z : NestedLiftPair n, F (liftProfile z) =
      ∑ p : LiftProfile n, (∏ i : Fin 4, (n.choose (p i).2.val) * (p i).2.val.choose (p i).1.val : ℕ) * F p := by
  classical
  calc
    _ = ∑ q : Σ p : LiftProfile n, {z : NestedLiftPair n // liftProfile z = p}, F q.1 := by
      symm
      apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv liftProfile)
      intro q
      exact congrArg F q.2.property.symm
    _ = ∑ p : LiftProfile n, ∑ _z : {z : NestedLiftPair n // liftProfile z = p}, F p := by
      rw [Fintype.sum_sigma]
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,liftProfile_fiber_card]

theorem balanced_pair_sum_eq_nested (h : ℝ) :
    (∑ z : Finset (LiftFiber n) × Finset (LiftFiber n),
      if BalancedNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0) =
    ∑ z : NestedLiftPair n, if ProfileCondition h (liftProfile z) then profileWeight (liftProfile z) else 0 := by
  classical
  let G := fun z : Finset (LiftFiber n) × Finset (LiftFiber n) =>
      if BalancedNeighborhoodPair h z.1 z.2 then witnessPairWeight z.1 z.2 else 0
  change ∑ z, G z = _
  have hG (z : Finset (LiftFiber n) × Finset (LiftFiber n)) (hz : ¬ z.1 ⊆ z.2) : G z = 0 := by
    have hn : ¬ BalancedNeighborhoodPair h z.1 z.2 := fun hh => hz hh.1.2.2.1
    exact if_neg hn
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun z : Finset (LiftFiber n) × Finset (LiftFiber n) => z.1 ⊆ z.2) G
  have hz : (∑ z : {z : Finset (LiftFiber n) × Finset (LiftFiber n) // ¬ z.1 ⊆ z.2}, G z.val) = 0 :=
    Finset.sum_eq_zero (fun z _ => hG z.val z.property)
  rw [hz,add_zero] at hsum
  calc
    _ = ∑ z : NestedLiftPair n, G z.val := by
      convert hsum.symm using 1
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      change (if BalancedNeighborhoodPair h z.val.1 z.val.2 then _ else _) = _
      by_cases hp : ProfileCondition h (liftProfile z)
      · rw [if_pos hp,if_pos ((profileCondition_liftProfile h z).mp hp),profileWeight_liftProfile]
      · rw [if_neg hp,if_neg (fun H => hp ((profileCondition_liftProfile h z).mpr H))]

theorem stdK4_badExpansion_profile_bound (h : ℝ) (n : ℕ) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ h) ≤
      ∑ p : LiftProfile n, (∏ i : Fin 4, (n.choose (p i).2.val) * (p i).2.val.choose (p i).1.val : ℕ) *
        (if ProfileCondition h p then profileWeight p else 0) := by
  refine (stdK4_badExpansion_balanced_union_bound h n).trans ?_
  rw [balanced_pair_sum_eq_nested]
  exact le_of_eq (sum_liftProfile (fun p => if ProfileCondition h p then profileWeight p else 0))

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.profileSizeA_liftProfile
#print axioms FarmerJohnson.CK.profileSizeB_liftProfile
#print axioms FarmerJohnson.CK.profileCondition_liftProfile
#print axioms FarmerJohnson.CK.profileWeight_liftProfile
#print axioms FarmerJohnson.CK.sum_liftProfile
#print axioms FarmerJohnson.CK.balanced_pair_sum_eq_nested
#print axioms FarmerJohnson.CK.stdK4_badExpansion_profile_bound
