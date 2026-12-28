import FarmerJohnson.CKSwitchLabels

/-! If a source configuration is reconstructible from its target
and label, then incoming switches inject into the target's possible
reverse labels. This is the count needed for involutive switches. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
attribute [local instance] Classical.propDecidable
variable {Ω L : Type*} [Fintype Ω] [Fintype L]

theorem incoming_count_le_of_reverse (f : Ω→L→Ω) (valid : Ω→L→Prop)
    (rev : Ω→L→Ω) (hrev : ∀ x l, valid x l → rev (f x l) l=x)
    (y : Ω) (T : Finset L)
    (hmem : ∀ x l, valid x l → f x l=y → l∈T) :
    (Finset.univ.filter (fun p : Ω×L => valid p.1 p.2 ∧ f p.1 p.2=y)).card ≤ T.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact hmem p.1 p.2 h.1 h.2
  · intro p hp q hq hpq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    have hp' := hrev p.1 p.2 h1.1
    have hq' := hrev q.1 q.2 h2.1
    rw [h1.2] at hp'
    rw [h2.2] at hq'
    exact Prod.ext (hp'.symm.trans (by simpa [hpq] using hq')) hpq

theorem switching_zero_mass_of_reverse_labels [Nonempty Ω] (bad : Ω→ℕ)
    (f : Ω→L→Ω) (valid : Ω→L→Prop)
    (rev : Ω→L→Ω) (hrev : ∀ x l, valid x l → rev (f x l) l=x)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b)
    (hdec : ∀ x l, valid x l → bad (f x l)<bad x)
    (hout : ∀ x, a*(bad x:ℝ)≤((Finset.univ.filter (valid x)).card:ℝ))
    (T : Ω→Finset L) (hmem : ∀ x l, valid x l → l∈T (f x l))
    (hT : ∀ y, ((T y).card:ℝ)≤b)
    (K : ℕ) (hK : b/a≤((K:ℝ)+1)/2) :
    1/(2*(1+b/a)^K) ≤ finiteEventMass (fun x => bad x=0) := by
  refine switching_zero_mass_of_labels bad f valid a b ha hb hdec hout ?_ K hK
  intro y
  have H := incoming_count_le_of_reverse f valid rev hrev y (T y)
    (fun x l hv hy => by simpa [hy] using hmem x l hv)
  exact (show ((_ : ℕ):ℝ)≤(T y).card by exact_mod_cast H).trans (hT y)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.incoming_count_le_of_reverse
#print axioms FarmerJohnson.CK.switching_zero_mass_of_reverse_labels
