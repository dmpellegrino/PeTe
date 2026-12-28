import FarmerJohnson.ZLatticeTransport

/-! Coordinatewise Lipschitz control on the embedded torus. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.LatticeCoordinates
open LatticeCycle LatticeCosets LatticeTransport

theorem hamming_triangle {ι : Type*} [Fintype ι] (a b c : ι → Bool) :
    CubeInvariant.hammingDist a c ≤
      CubeInvariant.hammingDist a b + CubeInvariant.hammingDist b c := by
  unfold CubeInvariant.hammingDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  cases a i <;> cases b i <;> cases c i <;> norm_num

variable (L : ℕ) [NeZero (2*L)]

theorem cycleNorm_nonneg (a : ZMod (2*L)) : 0 ≤ cycleNorm L a := by
  unfold cycleNorm
  apply le_min
  · positivity
  · have h : (a.val:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (le_of_lt (ZMod.val_lt a))
    linarith

theorem cycleNorm_add (a b : ZMod (2*L)) :
    cycleNorm L (a+b) ≤ cycleNorm L a + cycleNorm L b := by
  have h := hamming_triangle (embed L 0) (embed L a) (embed L (a+b))
  simp only [embed_isometry, sub_zero, add_sub_cancel_left] at h
  exact h

theorem cycleNorm_diff (a b : ZMod (2*L)) :
    |cycleNorm L a-cycleNorm L b| ≤ cycleNorm L (b-a) := by
  rw [abs_le]
  constructor
  · have h := cycleNorm_add L a (b-a)
    have hh : a+(b-a)=b := by abel
    rw [hh] at h
    linarith
  · have h := cycleNorm_add L b (a-b)
    have hh : b+(a-b)=a := by abel
    rw [hh, show a-b= -(b-a) by abel, cycleNorm_neg] at h
    linarith

theorem cycleNorm_nsmul (n : ℕ) (a : ZMod (2*L)) :
    cycleNorm L (n • a) ≤ (n:ℝ) * cycleNorm L a := by
  induction n with
  | zero => simp [cycleNorm_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (cycleNorm_add L (n • a) a).trans (add_le_add_right ih _)

theorem cycleNorm_intMul (n : ℤ) (a : ZMod (2*L)) :
    cycleNorm L ((n:ZMod (2*L)) * a) ≤ (n.natAbs:ℝ) * cycleNorm L a := by
  cases n with
  | ofNat n =>
    simpa [nsmul_eq_mul] using cycleNorm_nsmul L n a
  | negSucc n =>
    have he : ((Int.negSucc n : ℤ):ZMod (2*L)) * a = -(n.succ • a) := by
      simp [Int.cast_negSucc, nsmul_eq_mul, Nat.cast_succ]; ring
    rw [he, cycleNorm_neg]
    simpa using cycleNorm_nsmul L n.succ a

theorem cycleNorm_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod (2*L)) :
    cycleNorm L (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cycleNorm L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cycleNorm_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (cycleNorm_add L _ _).trans (add_le_add_left ih _)

variable {ι κ : Type*} [Fintype ι]

def coordValue (v : ι → κ → ℤ) (u : Torus L ι) (j : κ) : ℝ :=
  cycleNorm L (projection (fun k j => (v k j : ZMod (2*L))) u j)

theorem coordValue_bound (v : ι → κ → ℤ) (u u' : Torus L ι) (j : κ) :
    |coordValue L v u j-coordValue L v u' j| ≤
      weightedDist L (fun k => ((v k j).natAbs:ℝ)) (torusEmbed L u) (torusEmbed L u') := by
  rw [weightedDist_embed]
  unfold coordValue
  apply (cycleNorm_diff L _ _).trans
  have he : projection (fun k j => (v k j : ZMod (2*L))) u' j -
      projection (fun k j => (v k j : ZMod (2*L))) u j =
      ∑ k, (v k j : ZMod (2*L)) * (u' k-u k) := by
    unfold projection
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  apply (cycleNorm_sum L Finset.univ _).trans
  exact Finset.sum_le_sum (fun k _ => cycleNorm_intMul L (v k j) (u' k-u k))

/-- On the lower half of the cycle the distance from zero equals the integer itself. -/
theorem cycleNorm_natCast (n : ℕ) (hn : n≤L) :
    cycleNorm L (n : ZMod (2*L)) = n := by
  have hL : 0<L := by have h := NeZero.pos (2*L); omega
  have hlt : n<2*L := by omega
  unfold cycleNorm
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, min_eq_left]
  have h : (n:ℝ) ≤ L := by exact_mod_cast hn
  linarith

end FarmerJohnson.LatticeCoordinates

#print axioms FarmerJohnson.LatticeCoordinates.hamming_triangle
#print axioms FarmerJohnson.LatticeCoordinates.cycleNorm_add
#print axioms FarmerJohnson.LatticeCoordinates.cycleNorm_diff
#print axioms FarmerJohnson.LatticeCoordinates.cycleNorm_intMul
#print axioms FarmerJohnson.LatticeCoordinates.cycleNorm_sum
#print axioms FarmerJohnson.LatticeCoordinates.coordValue_bound
#print axioms FarmerJohnson.LatticeCoordinates.cycleNorm_natCast
