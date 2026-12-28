import FarmerJohnson.ZZZZLatticeVector

/-! Finite lower-half integer sets: actual column choice, lift, uniform nonempty
fibers, and exact displacement of fiber matchings for the lattice lift. -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.LatticeLift
open LatticeCycle LatticeCosets LatticeTransport LatticeVector

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
variable (x : α → κ → ℕ)

abbrev Labels (x : α → κ → ℕ) := κ ⊕ {ab : α × α // x ab.1 ≠ x ab.2}

noncomputable instance : Fintype (Labels x) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Labels x) := Classical.decEq _

def columns : Labels x → κ → ℤ
  | Sum.inl k => fun j => if k=j then 1 else 0
  | Sum.inr ab => fun j => (x ab.val.2 j : ℤ)-(x ab.val.1 j : ℤ)

variable (L : ℕ) [NeZero (2*L)]

def modColumns (k : Labels x) (j : κ) : ZMod (2*L) := columns x k j

def residue (a : α) (j : κ) : ZMod (2*L) := x a j

omit [NeZero (2*L)] in
theorem projection_onto :
    Function.Surjective (projection (modColumns x L)) := by
  apply projection_surjective (modColumns x L) Sum.inl
  intro j l
  by_cases h : j=l <;> simp [modColumns, columns, h]

abbrev PointFiber (a : α) := Fiber (modColumns x L) (residue x L a)

omit [NeZero (2*L)] in
theorem pointFiber_nonempty (a : α) : Nonempty (PointFiber x L a) :=
  fiber_nonempty _ (projection_onto x L) _

variable (q : ℝ≥0∞) [Fact (1≤q)] [Nonempty κ]

def point (a : α) : Vec q κ := vec q (fun j => (x a j:ℝ))

omit [Fintype α] [Nonempty κ] in
theorem basis_weight_pos (k : Labels x) : 0 < weights q (columns x) k := by
  unfold weights
  apply norm_pos_iff.mpr
  intro h
  cases k with
  | inl j =>
    have hh := congrArg (fun u : Vec q κ => u j) h
    change ((columns x (Sum.inl j) j : ℤ):ℝ)=0 at hh
    norm_num [columns] at hh
  | inr ab =>
    apply ab.property
    funext j
    have hh := congrArg (fun u : Vec q κ => u j) h
    change (((x ab.val.2 j:ℤ)-(x ab.val.1 j:ℤ):ℤ):ℝ)=0 at hh
    push_cast at hh
    exact_mod_cast (sub_eq_zero.mp hh).symm

omit [Fintype α] [Fintype κ] [NeZero (2*L)] [Nonempty κ] in
theorem pair_column (a b : α) (h : x a ≠ x b) :
    (fun j => (1:ZMod (2*L))*modColumns x L (Sum.inr ⟨(a,b),h⟩) j) =
      residue x L b-residue x L a := by
  funext j
  simp [modColumns, columns, residue]

def pairMatching (a b : α) (h : x a ≠ x b) :
    PointFiber x L a ≃ PointFiber x L b :=
  columnMatching (modColumns x L) _ _ (Sum.inr ⟨(a,b),h⟩) 1 (pair_column x L a b h)

omit [Fintype α] [Nonempty κ] in
theorem pair_weight (a b : α) (h : x a≠x b) :
    weights q (columns x) (Sum.inr ⟨(a,b),h⟩) = dist (point x q a) (point x q b) := by
  rw [dist_eq_norm, norm_sub_rev]
  unfold weights
  congr 1
  ext j
  change (((x b j:ℤ)-(x a j:ℤ):ℤ):ℝ) = (x b j:ℝ)-(x a j:ℝ)
  push_cast
  rfl

omit [Nonempty κ] in
/-- Every distinct pair has a measure-preserving matching of its fibers with
constant Hamming cost equal to the original ℓq distance. -/
theorem pairMatching_exact (a b : α) (h : x a ≠ x b) (u : PointFiber x L a) :
    weightedDist L (weights q (columns x)) (torusEmbed L u.val)
        (torusEmbed L (pairMatching x L a b h u).val) =
      dist (point x q a) (point x q b) := by
  rw [← pair_weight x q a b h]
  exact columnMatching_distance L _ _ _ _ _ 1 (pair_column x L a b h) (Or.inl rfl) u

def fullLift : BlockCube L (Labels x) → Vec q κ := lift q L (columns x)

theorem fullLift_contraction (u v : BlockCube L (Labels x)) :
    dist (fullLift x L q u) (fullLift x L q v) ≤ weightedDist L (weights q (columns x)) u v := by
  rw [dist_eq_norm]
  exact lift_contraction q L (columns x) u v

omit [Fact (1≤q)] [Nonempty κ] in
theorem fullLift_fiber (hx : ∀ a j, x a j≤L) (a : α) (u : PointFiber x L a) :
    fullLift x L q (torusEmbed L u.val) = point x q a :=
  lift_on_fiber q L (columns x) (x a) (hx a) u

end FarmerJohnson.LatticeLift

#print axioms FarmerJohnson.LatticeLift.projection_onto
#print axioms FarmerJohnson.LatticeLift.pointFiber_nonempty
#print axioms FarmerJohnson.LatticeLift.basis_weight_pos
#print axioms FarmerJohnson.LatticeLift.pairMatching_exact
#print axioms FarmerJohnson.LatticeLift.fullLift_contraction
#print axioms FarmerJohnson.LatticeLift.fullLift_fiber
