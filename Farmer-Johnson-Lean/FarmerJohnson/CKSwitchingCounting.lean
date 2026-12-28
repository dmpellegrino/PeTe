import FarmerJohnson.CKLiftEvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite switching estimate: positive low levels have many
downward switches, and lower levels have bounded incoming switches.
Double-counting yields a uniform positive mass of the zero level. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {Ω : Type*} [Fintype Ω]

def badLevel (bad : Ω → ℕ) (k : ℕ) : Finset Ω := Finset.univ.filter (fun x => bad x=k)

def badSublevel (bad : Ω → ℕ) (k : ℕ) : Finset Ω := Finset.univ.filter (fun x => bad x ≤ k)

theorem mem_badLevel (bad : Ω→ℕ) (k : ℕ) (x : Ω) :
    x∈badLevel bad k ↔ bad x=k := by simp [badLevel]

theorem mem_badSublevel (bad : Ω→ℕ) (k : ℕ) (x : Ω) :
    x∈badSublevel bad k ↔ bad x≤k := by simp [badSublevel]

theorem badSublevel_zero (bad : Ω→ℕ) : badSublevel bad 0 = badLevel bad 0 := by
  ext x
  simp [mem_badLevel,mem_badSublevel]

theorem badSublevel_succ_card (bad : Ω→ℕ) (k : ℕ) :
    (badSublevel bad (k+1)).card = (badLevel bad (k+1)).card+(badSublevel bad k).card := by
  classical
  have h : badSublevel bad (k+1) = badLevel bad (k+1) ∪ badSublevel bad k := by
    ext x
    simp only [mem_badLevel,mem_badSublevel,Finset.mem_union]
    omega
  rw [h,Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun x hx hy => by
    rw [mem_badLevel] at hx
    rw [mem_badSublevel] at hy
    omega)

/-- Switches can be counted with multiplicity or arbitrary
nonnegative weights. Incoming and outgoing totals are not assumed
to use the same number of switch choices. -/
theorem switching_level_bound (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (a b : ℝ) (ha : 0<a) (hW : ∀ x y, 0≤W x y) (k : ℕ)
    (hout : ∀ x, bad x=k+1 → a≤ ∑ y∈badSublevel bad k, W x y)
    (hin : ∀ y, ∑ x : Ω, W x y ≤ b) :
    (badLevel bad (k+1)).card ≤ (b/a)*((badSublevel bad k).card:ℝ) := by
  classical
  have H : a*((badLevel bad (k+1)).card:ℝ) ≤ b*((badSublevel bad k).card:ℝ) := by
    calc
      _ = ∑ _x∈badLevel bad (k+1), a := by simp [mul_comm]
      _ ≤ ∑ x∈badLevel bad (k+1), ∑ y∈badSublevel bad k, W x y :=
        Finset.sum_le_sum (fun x hx => hout x ((mem_badLevel bad _ _).mp hx))
      _ = ∑ y∈badSublevel bad k, ∑ x∈badLevel bad (k+1), W x y := Finset.sum_comm
      _ ≤ ∑ y∈badSublevel bad k, b := by
        apply Finset.sum_le_sum
        intro y hy
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => hW x y)).trans (hin y)
      _ = _ := by simp [mul_comm]
  have H' : ((badLevel bad (k+1)).card:ℝ) ≤ b*((badSublevel bad k).card:ℝ)/a :=
    (le_div_iff₀ ha).mpr (by simpa [mul_comm] using H)
  simpa [div_mul_eq_mul_div] using H'

/-- Cumulative number of configurations up to level K is at most
the zero-level count times a geometric factor. -/
theorem switching_sublevel_bound (bad : Ω→ℕ) (W : Ω→Ω→ℝ)
    (a b : ℝ) (ha : 0<a) (hb : 0≤b) (hW : ∀ x y, 0≤W x y) (K : ℕ)
    (hout : ∀ k<K, ∀ x, bad x=k+1 → a≤ ∑ y∈badSublevel bad k, W x y)
    (hin : ∀ y, ∑ x : Ω, W x y ≤ b) :
    ((badSublevel bad K).card:ℝ) ≤ (1+b/a)^K*((badLevel bad 0).card:ℝ) := by
  induction K with
  | zero => simp [badSublevel_zero]
  | succ k ih =>
    have H := switching_level_bound bad W a b ha hW k (hout k (Nat.lt_succ_self _)) hin
    have Hprev := ih (fun j hj => hout j (Nat.lt_succ_of_lt hj))
    have hfactor : 0≤1+b/a := by positivity
    rw [badSublevel_succ_card,Nat.cast_add,pow_succ]
    calc
      _ ≤ (1+b/a)*((badSublevel bad k).card:ℝ) := by linarith
      _ ≤ (1+b/a)*((1+b/a)^k*((badLevel bad 0).card:ℝ)) :=
        mul_le_mul_of_nonneg_left Hprev hfactor
      _ = _ := by ring

/-- Elementary finite Markov estimate: if the expected bad count is
at most (K+1)/2, then at least half the sample space lies below K. -/
theorem switching_markov_sublevel (bad : Ω→ℕ) (K : ℕ)
    (hE : ∑ x : Ω, (bad x:ℝ) ≤ ((K:ℝ)+1)*(Fintype.card Ω:ℝ)/2) :
    (Fintype.card Ω:ℝ)/2 ≤ ((badSublevel bad K).card:ℝ) := by
  classical
  let C := Finset.univ \ badSublevel bad K
  have hC : (C.card:ℝ)+((badSublevel bad K).card:ℝ) = Fintype.card Ω := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (badSublevel bad K))
  have hcount : ((K:ℝ)+1)*(C.card:ℝ) ≤ ∑ x : Ω, (bad x:ℝ) := by
    calc
      _ = ∑ _x∈C, ((K:ℝ)+1) := by simp [mul_comm]; ring
      _ ≤ ∑ x∈C, (bad x:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have h : K+1 ≤ bad x := by
          have h' := (Finset.mem_sdiff.mp hx).2
          rw [mem_badSublevel] at h'
          omega
        exact_mod_cast h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => Nat.cast_nonneg _)
  have hk : 0 < (K:ℝ)+1 := by positivity
  have HE : (C.card:ℝ) ≤ (Fintype.card Ω:ℝ)/2 := by
    apply le_of_mul_le_mul_left _ hk
    linarith [hcount.trans hE]
  linarith

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_badLevel
#print axioms FarmerJohnson.CK.mem_badSublevel
#print axioms FarmerJohnson.CK.badSublevel_zero
#print axioms FarmerJohnson.CK.badSublevel_succ_card
#print axioms FarmerJohnson.CK.switching_level_bound
#print axioms FarmerJohnson.CK.switching_sublevel_bound
#print axioms FarmerJohnson.CK.switching_markov_sublevel
