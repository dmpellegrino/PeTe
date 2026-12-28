import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! The algebraic coset matching in the cyclic-coordinate lattice lift. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.LatticeCosets

variable {R ι κ : Type*} [CommRing R] [Fintype ι]

def projection (columns : ι → κ → R) (u : ι → R) : κ → R :=
  fun j => ∑ k, u k * columns k j

theorem projection_add (columns : ι → κ → R) (u v : ι → R) :
    projection columns (u+v) = projection columns u + projection columns v := by
  funext j
  simp [projection, add_mul, Finset.sum_add_distrib]

theorem projection_neg (columns : ι → κ → R) (u : ι → R) :
    projection columns (-u) = -projection columns u := by
  funext j
  simp [projection, Finset.sum_neg_distrib]

def single [DecidableEq ι] (k : ι) (a : R) : ι → R :=
  fun i => if i=k then a else 0

theorem projection_single [DecidableEq ι] (columns : ι → κ → R) (k : ι) (a : R) :
    projection columns (single k a) = fun j => a * columns k j := by
  funext j
  unfold projection single
  simp [ite_mul]

theorem projection_sum {η : Type*} (columns : ι → κ → R) (s : Finset η)
    (u : η → ι → R) :
    projection columns (∑ t ∈ s, u t) = ∑ t ∈ s, projection columns (u t) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext j; simp [projection]
  | insert t s ht ih => simp [ht, projection_add, ih]

theorem projection_surjective [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (columns : ι → κ → R) (basis : κ → ι)
    (hb : ∀ j l, columns (basis j) l = if j=l then 1 else 0) :
    Function.Surjective (projection columns) := by
  intro x
  refine ⟨∑ j, single (basis j) (x j), ?_⟩
  rw [projection_sum]
  funext l
  simp [projection_single, hb, mul_ite]

abbrev Fiber (columns : ι → κ → R) (x : κ → R) :=
  {u : ι → R // projection columns u = x}

/-- Translation by a chosen increment is a bijection between the corresponding fibers. -/
def fiberTranslation (columns : ι → κ → R) (x y : κ → R) (h : ι → R)
    (hh : projection columns h = y-x) : Fiber columns x ≃ Fiber columns y where
  toFun u := ⟨u.val+h, by rw [projection_add, u.property, hh]; abel⟩
  invFun u := ⟨u.val + -h, by rw [projection_add, u.property, projection_neg, hh]; abel⟩
  left_inv u := Subtype.ext (by change u.val+h + -h=u.val; abel)
  right_inv u := Subtype.ext (by change u.val + -h+h=u.val; abel)

theorem fiberTranslation_apply (columns : ι → κ → R) (x y : κ → R) (h : ι → R)
    (hh : projection columns h = y-x) (u : Fiber columns x) (i : ι) :
    (fiberTranslation columns x y h hh u).val i = u.val i+h i := rfl

/-- A one-column matching, including the signs in the paper by choosing a=1 or a=-1. -/
def columnMatching [DecidableEq ι] (columns : ι → κ → R) (x y : κ → R)
    (k : ι) (a : R) (ha : (fun j => a*columns k j) = y-x) :
    Fiber columns x ≃ Fiber columns y :=
  fiberTranslation columns x y (single k a) ((projection_single columns k a).trans ha)

theorem columnMatching_apply [DecidableEq ι] (columns : ι → κ → R) (x y : κ → R)
    (k : ι) (a : R) (ha : (fun j => a*columns k j) = y-x)
    (u : Fiber columns x) (i : ι) :
    (columnMatching columns x y k a ha u).val i = u.val i + (if i=k then a else 0) := rfl

theorem fiber_nonempty (columns : ι → κ → R)
    (hs : Function.Surjective (projection columns)) (x : κ → R) : Nonempty (Fiber columns x) :=
  let ⟨u,hu⟩ := hs x
  ⟨⟨u,hu⟩⟩

variable [Fintype R]

noncomputable instance fiberFintype (columns : ι → κ → R) (x : κ → R) :
    Fintype (Fiber columns x) := Fintype.ofFinite _

theorem columnMatching_card [DecidableEq ι] (columns : ι → κ → R) (x y : κ → R)
    (k : ι) (a : R) (ha : (fun j => a*columns k j) = y-x) :
    Fintype.card (Fiber columns x) = Fintype.card (Fiber columns y) :=
  Fintype.card_congr (columnMatching columns x y k a ha)

/-- The matching preserves the counting measure, hence also the uniform probability. -/
theorem columnMatching_sum [DecidableEq ι] (columns : ι → κ → R) (x y : κ → R)
    (k : ι) (a : R) (ha : (fun j => a*columns k j) = y-x) (f : Fiber columns y → ℝ) :
    (∑ u : Fiber columns x, f (columnMatching columns x y k a ha u)) =
      ∑ v : Fiber columns y, f v :=
  Equiv.sum_comp (columnMatching columns x y k a ha) f

end FarmerJohnson.LatticeCosets

#print axioms FarmerJohnson.LatticeCosets.projection_add
#print axioms FarmerJohnson.LatticeCosets.projection_single
#print axioms FarmerJohnson.LatticeCosets.projection_surjective
#print axioms FarmerJohnson.LatticeCosets.fiberTranslation
#print axioms FarmerJohnson.LatticeCosets.columnMatching_apply
#print axioms FarmerJohnson.LatticeCosets.fiber_nonempty
#print axioms FarmerJohnson.LatticeCosets.columnMatching_card
#print axioms FarmerJohnson.LatticeCosets.columnMatching_sum
