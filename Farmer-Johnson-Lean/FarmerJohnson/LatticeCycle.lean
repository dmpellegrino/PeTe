import FarmerJohnson.CubeInvariant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Explicit isometric encoding of a cycle of length 2L in L Hamming bits. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.LatticeCycle

def bits (L a : ℕ) : Fin L → Bool := fun i =>
  if a ≤ L then decide (i.val < a) else decide (a-L ≤ i.val)

def prefixBit (k : ℕ) (i : Fin L) : ℝ := if i.val < k then 1 else 0

theorem prefix_sum (L k : ℕ) (hk : k ≤ L) :
    (∑ i : Fin L, prefixBit k i) = k := by
  unfold prefixBit
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<k then (1:ℝ) else 0), ← Finset.sum_filter]
  have heq : (Finset.range L).filter (fun j => j<k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq]
  simp

theorem hammingDist_comm {ι : Type*} [Fintype ι] (a b : ι → Bool) :
    CubeInvariant.hammingDist a b = CubeInvariant.hammingDist b a := by
  unfold CubeInvariant.hammingDist
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : a i=b i <;> simp [h, eq_comm]

theorem bits_ordered (L a b : ℕ) (hab : a ≤ b) (hb₂ : b < 2*L) :
    CubeInvariant.hammingDist (bits L a) (bits L b) =
      min ((b:ℝ)-a) (2*(L:ℝ)-((b:ℝ)-a)) := by
  unfold CubeInvariant.hammingDist
  by_cases hb : b ≤ L
  · have ha : a ≤ L := hab.trans hb
    have hpt (i : Fin L) :
        (if bits L a i = bits L b i then (0:ℝ) else 1) = prefixBit b i-prefixBit a i := by
      by_cases hi : i.val<a <;> by_cases hj : i.val<b <;> simp [bits, ha, hb, prefixBit, hi, hj]; omega
    simp only [hpt, Finset.sum_sub_distrib, prefix_sum L b hb, prefix_sum L a ha]
    rw [min_eq_left]
    have ha' : (a:ℝ)≤b := by exact_mod_cast hab
    have hb' : (b:ℝ)≤L := by exact_mod_cast hb
    have ha0 : 0≤(a:ℝ) := by positivity
    linarith
  · by_cases ha : a ≤ L
    · have hsub : b-L ≤ L := by omega
      have hcast : ((b-L:ℕ):ℝ) = (b:ℝ)-L := Nat.cast_sub (by omega)
      by_cases hs : b-L ≤ a
      · have hpt (i : Fin L) :
            (if bits L a i = bits L b i then (0:ℝ) else 1) =
              1+prefixBit (b-L) i-prefixBit a i := by
          by_cases hi : i.val<a <;> by_cases hj : i.val<b-L <;>
            simp [bits, ha, hb, prefixBit, hi, hj, Nat.le_of_not_gt, Nat.not_le.mpr] <;> omega
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_one, prefix_sum L (b-L) hsub, prefix_sum L a ha, hcast]
        rw [min_eq_left]
        · ring
        · have hs' : ((b-L:ℕ):ℝ) ≤ a := by exact_mod_cast hs
          rw [hcast] at hs'
          linarith
      · have hpt (i : Fin L) :
            (if bits L a i = bits L b i then (0:ℝ) else 1) =
              1+prefixBit a i-prefixBit (b-L) i := by
          by_cases hi : i.val<a <;> by_cases hj : i.val<b-L <;>
            simp [bits, ha, hb, prefixBit, hi, hj, Nat.le_of_not_gt, Nat.not_le.mpr] <;> omega
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_one, prefix_sum L (b-L) hsub, prefix_sum L a ha, hcast]
        rw [min_eq_right]
        · ring
        · have hs' : (a:ℝ) ≤ (b-L:ℕ) := by exact_mod_cast (show a≤b-L by omega)
          rw [hcast] at hs'
          linarith
    · have ha' : a-L≤L := by omega
      have hb' : b-L≤L := by omega
      have hpt (i : Fin L) :
          (if bits L a i = bits L b i then (0:ℝ) else 1) =
            prefixBit (b-L) i-prefixBit (a-L) i := by
        by_cases hi : i.val<a-L <;> by_cases hj : i.val<b-L <;>
          simp [bits, ha, hb, prefixBit, hi, hj, Nat.le_of_not_gt, Nat.not_le.mpr] <;> omega
      simp only [hpt, Finset.sum_sub_distrib, prefix_sum L (b-L) hb', prefix_sum L (a-L) ha',
        Nat.cast_sub (show L≤b by omega), Nat.cast_sub (show L≤a by omega)]
      rw [min_eq_left]
      · ring
      · have ha₂ : (L:ℝ) ≤ a := by exact_mod_cast (show L≤a by omega)
        have hb₂' : (b:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (show b≤2*L by omega)
        linarith

def embed (L : ℕ) (a : ZMod (2*L)) : Fin L → Bool := bits L a.val

def cycleNorm (L : ℕ) (a : ZMod (2*L)) : ℝ :=
  min (a.val:ℝ) (2*(L:ℝ)-a.val)

theorem cycleNorm_neg (L : ℕ) [NeZero (2*L)] (a : ZMod (2*L)) :
    cycleNorm L (-a) = cycleNorm L a := by
  by_cases ha : a=0
  · simp [ha]
  · letI : NeZero a := ⟨ha⟩
    unfold cycleNorm
    rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (le_of_lt (ZMod.val_lt a)), Nat.cast_mul]
    push_cast
    rw [min_comm]
    congr 1; ring

theorem embed_isometry (L : ℕ) [NeZero (2*L)] (a b : ZMod (2*L)) :
    CubeInvariant.hammingDist (embed L a) (embed L b) = cycleNorm L (b-a) := by
  by_cases h : a.val≤b.val
  · rw [embed, embed, bits_ordered L a.val b.val h (ZMod.val_lt b), cycleNorm, ZMod.val_sub h,
      Nat.cast_sub h]
  · have hh : b.val≤a.val := by omega
    rw [hammingDist_comm, embed, embed, bits_ordered L b.val a.val hh (ZMod.val_lt a)]
    have he : b-a= -(a-b) := by abel
    rw [he, cycleNorm_neg, cycleNorm, ZMod.val_sub hh, Nat.cast_sub hh]

theorem cycleNorm_one (L : ℕ) [NeZero (2*L)] : cycleNorm L 1 = 1 := by
  have hL : 0<L := by have h := NeZero.pos (2*L); omega
  have hn : 2*L ≠ 1 := by omega
  unfold cycleNorm
  rw [ZMod.val_one'' hn]
  norm_num
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  linarith

theorem embed_step (L : ℕ) [NeZero (2*L)] (a : ZMod (2*L)) :
    CubeInvariant.hammingDist (embed L a) (embed L (a+1)) = 1 := by
  rw [embed_isometry, show a+1-a=1 by abel, cycleNorm_one]

theorem embed_step_neg (L : ℕ) [NeZero (2*L)] (a : ZMod (2*L)) :
    CubeInvariant.hammingDist (embed L a) (embed L (a-1)) = 1 := by
  rw [embed_isometry, show a-1-a= -1 by abel, cycleNorm_neg, cycleNorm_one]

end FarmerJohnson.LatticeCycle

#print axioms FarmerJohnson.LatticeCycle.prefix_sum
#print axioms FarmerJohnson.LatticeCycle.bits_ordered
#print axioms FarmerJohnson.LatticeCycle.cycleNorm_neg
#print axioms FarmerJohnson.LatticeCycle.embed_isometry
#print axioms FarmerJohnson.LatticeCycle.cycleNorm_one
#print axioms FarmerJohnson.LatticeCycle.embed_step
#print axioms FarmerJohnson.LatticeCycle.embed_step_neg
