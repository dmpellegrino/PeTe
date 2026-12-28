import FarmerJohnson.CKRelativeGirth

/-! Relative girth bounds need only be established when the preceding
sample space is nonempty. The induction supplies this hypothesis. -/
open Filter Topology
open scoped ENat
namespace FarmerJohnson.CK
noncomputable section
universe u

theorem nonempty_of_positive_mass {Ω : Type*} [Fintype Ω]
    (P : Ω→Prop) (h : 0<finiteEventMass P) : Nonempty {x : Ω // P x} := by
  classical
  letI : Fintype {x : Ω // P x} := Fintype.ofFinite _
  rw [finiteEventMass_card_subtype P] at h
  have hc : (Fintype.card {x : Ω // P x}:ℝ)≠0 := by
    intro hz
    rw [hz,zero_div] at h
    exact (lt_irrefl _ h)
  have hcn : Fintype.card {x : Ω // P x}≠0 := by exact_mod_cast hc
  exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcn)

def ConditionalRelativeGirthLower : Prop :=
  ∀ (S : Type u) [Fintype S] (m : ℕ), ∃ c : ℝ, 0<c ∧
    ∀ᶠ n : ℕ in atTop, Nonempty {ξ : LiftAssignments S n // highGirthEvent S n m ξ} →
      c ≤ relativeHighGirthMass S n m

theorem eventuallyGirth_of_conditional_relative (h : ConditionalRelativeGirthLower.{u})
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
    exact mul_le_mul hnprev (hnnext (nonempty_of_positive_mass _ (hc.trans_le hnprev))) hd.le
      (finiteEventMass_nonneg _)

theorem frequentGirth_of_conditional_relative (h : ConditionalRelativeGirthLower.{u}) :
    FrequentGirth.{u} := by
  intro S inst M
  obtain ⟨c,hc,he⟩ := eventuallyGirth_of_conditional_relative h S M
  exact ⟨c,hc,he.frequently⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.nonempty_of_positive_mass
#print axioms FarmerJohnson.CK.eventuallyGirth_of_conditional_relative
#print axioms FarmerJohnson.CK.frequentGirth_of_conditional_relative
