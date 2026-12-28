import FarmerJohnson.CubeInvariant
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Appendix A: the four non-translation-invariant pairs of the
three-dimensional Hamming cube. Vertices are indexed by binary Fin 8.
The Hilbert quadratic estimate is an explicit Walsh sum of squares. -/

noncomputable section
namespace FarmerJohnson.CubeThree

def distNat (v w : Fin 8) : ℕ :=
  (if v.val.testBit 0 = w.val.testBit 0 then 0 else 1) +
  (if v.val.testBit 1 = w.val.testBit 1 then 0 else 1) +
  (if v.val.testBit 2 = w.val.testBit 2 then 0 else 1)

def ScalarContract (g : Fin 8 → ℝ) : Prop :=
  ∀ v w, |g v-g w| ≤ (distNat v w : ℝ)

def scalarValue (g : Fin 8 → ℝ) : ℝ :=
  (|g 0-g 6| + |g 3-g 5| + |g 1-g 2| + |g 4-g 7|)/4

theorem scalarValue_le_one (g : Fin 8 → ℝ) (hg : ScalarContract g) :
    scalarValue g ≤ 1 := by
  have h01 := hg 0 1
  rw [show distNat 0 1 = 1 by decide, Nat.cast_one] at h01
  have h01a := abs_le.mp h01
  have h02 := hg 0 2
  rw [show distNat 0 2 = 1 by decide, Nat.cast_one] at h02
  have h02a := abs_le.mp h02
  have h04 := hg 0 4
  rw [show distNat 0 4 = 1 by decide, Nat.cast_one] at h04
  have h04a := abs_le.mp h04
  have h13 := hg 1 3
  rw [show distNat 1 3 = 1 by decide, Nat.cast_one] at h13
  have h13a := abs_le.mp h13
  have h15 := hg 1 5
  rw [show distNat 1 5 = 1 by decide, Nat.cast_one] at h15
  have h15a := abs_le.mp h15
  have h23 := hg 2 3
  rw [show distNat 2 3 = 1 by decide, Nat.cast_one] at h23
  have h23a := abs_le.mp h23
  have h26 := hg 2 6
  rw [show distNat 2 6 = 1 by decide, Nat.cast_one] at h26
  have h26a := abs_le.mp h26
  have h37 := hg 3 7
  rw [show distNat 3 7 = 1 by decide, Nat.cast_one] at h37
  have h37a := abs_le.mp h37
  have h45 := hg 4 5
  rw [show distNat 4 5 = 1 by decide, Nat.cast_one] at h45
  have h45a := abs_le.mp h45
  have h46 := hg 4 6
  rw [show distNat 4 6 = 1 by decide, Nat.cast_one] at h46
  have h46a := abs_le.mp h46
  have h57 := hg 5 7
  rw [show distNat 5 7 = 1 by decide, Nat.cast_one] at h57
  have h57a := abs_le.mp h57
  have h67 := hg 6 7
  rw [show distNat 6 7 = 1 by decide, Nat.cast_one] at h67
  have h67a := abs_le.mp h67
  unfold scalarValue
  all_goals by_cases h06 : g 0 ≤ g 6 <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr h06)] | rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h06))]
  all_goals by_cases h35 : g 3 ≤ g 5 <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr h35)] | rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h35))]
  all_goals by_cases h12 : g 1 ≤ g 2 <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr h12)] | rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h12))]
  all_goals by_cases h47 : g 4 ≤ g 7 <;>
    first | rw [abs_of_nonpos (sub_nonpos.mpr h47)] | rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h47))]
  all_goals linarith


def bitCountInt (v : Fin 8) : ℤ :=
  (if v.val.testBit 0 then 1 else 0) +
  (if v.val.testBit 1 then 1 else 0) +
  (if v.val.testBit 2 then 1 else 0)

def bitCount (v : Fin 8) : ℝ := (bitCountInt v : ℝ)

theorem bitCount_contraction : ScalarContract bitCount := by
  have h : ∀ v w : Fin 8, |bitCountInt v-bitCountInt w| ≤ (distNat v w:ℤ) := by decide
  intro v w
  unfold bitCount
  exact_mod_cast h v w

theorem bitCount_value : scalarValue bitCount = 1 := by
  unfold scalarValue bitCount
  rw [show bitCountInt 0=0 by decide, show bitCountInt 6=2 by decide,
    show bitCountInt 3=2 by decide, show bitCountInt 5=2 by decide,
    show bitCountInt 1=1 by decide, show bitCountInt 2=1 by decide,
    show bitCountInt 4=1 by decide, show bitCountInt 7=3 by decide]
  norm_num

def scalarSup : ℝ := sSup (Set.range (fun g : {g : Fin 8 → ℝ // ScalarContract g} =>
  scalarValue g.val))

theorem scalarSup_exact : scalarSup = 1 := by
  unfold scalarSup
  apply IsGreatest.csSup_eq
  exact ⟨⟨⟨bitCount,bitCount_contraction⟩,bitCount_value⟩,by
    rintro _ ⟨g,rfl⟩
    exact scalarValue_le_one g.val g.property⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def E1 (F : Fin 8 → H) : ℝ :=
  ‖F 0-F 4‖^2+‖F 1-F 5‖^2+‖F 2-F 6‖^2+‖F 3-F 7‖^2

def E2 (F : Fin 8 → H) : ℝ :=
  ‖F 0-F 2‖^2+‖F 1-F 3‖^2+‖F 4-F 6‖^2+‖F 5-F 7‖^2

def E3 (F : Fin 8 → H) : ℝ :=
  ‖F 0-F 1‖^2+‖F 2-F 3‖^2+‖F 4-F 5‖^2+‖F 6-F 7‖^2

def diagonalEnergy (F : Fin 8 → H) : ℝ :=
  ‖F 0-F 6‖^2+‖F 3-F 5‖^2+‖F 1-F 2‖^2+‖F 4-F 7‖^2

def hilbertValue (F : Fin 8 → H) : ℝ :=
  (‖F 0-F 6‖+‖F 3-F 5‖+‖F 1-F 2‖+‖F 4-F 7‖)/4

def walsh1 (F : Fin 8 → H) := F 0-F 1+F 2-F 3+F 4-F 5+F 6-F 7
def walsh6 (F : Fin 8 → H) := F 0+F 1-F 2-F 3-F 4-F 5+F 6+F 7
def walsh3 (F : Fin 8 → H) := F 0-F 1-F 2+F 3+F 4-F 5-F 6+F 7
def walsh4 (F : Fin 8 → H) := F 0+F 1+F 2+F 3-F 4-F 5-F 6-F 7
def walsh5 (F : Fin 8 → H) := F 0-F 1+F 2-F 3-F 4+F 5-F 6+F 7
def walsh7 (F : Fin 8 → H) := F 0-F 1-F 2+F 3-F 4+F 5+F 6-F 7

set_option maxHeartbeats 1000000 in
/-- Exact quadratic form identity, before specializing r=√2. -/
theorem walsh_identity (F : Fin 8 → H) (r : ℝ) :
    8*(r/2*(E1 F+E3 F)+E2 F-diagonalEnergy F) =
      2*(r+1)*‖walsh7 F‖^2+2*(r-1)*‖walsh5 F‖^2+
      ((r-1)*‖walsh1 F‖^2+2*@inner ℝ H _ (walsh1 F) (walsh6 F)+(r+1)*‖walsh6 F‖^2)+
      ((r+1)*‖walsh3 F‖^2-2*@inner ℝ H _ (walsh3 F) (walsh4 F)+(r-1)*‖walsh4 F‖^2) := by
  simp only [E1,E2,E3,diagonalEnergy,walsh1,walsh6,walsh3,walsh4,walsh5,walsh7,
    norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_comm]
  ring

/-- Each remaining 2×2 Walsh block has determinant zero and positive trace. -/
theorem block_positive (r : ℝ) (hr : r^2=2) (hr1 : 1 ≤ r) (u v : H) :
    0 ≤ (r-1)*‖u‖^2+2*@inner ℝ H _ u v+(r+1)*‖v‖^2 := by
  have hrA : 0 ≤ r-1 := by linarith
  have hrB : 0 ≤ r+1 := by linarith
  have hp : (r-1)*(r+1)=1 := by nlinarith
  have hp2 : (r-1)*(r+1)^2=r+1 := by rw [pow_two,← mul_assoc,hp,one_mul]
  calc
    0 ≤ (r-1)*‖u+(r+1) • v‖^2 := mul_nonneg hrA (sq_nonneg _)
    _ = (r-1)*‖u‖^2+2*((r-1)*(r+1))*@inner ℝ H _ u v+
        ((r-1)*(r+1)^2)*‖v‖^2 := by
      rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hrB,mul_pow]
      ring
    _ = _ := by rw [hp,hp2]; ring

theorem block_positive_neg (r : ℝ) (hr : r^2=2) (hr1 : 1 ≤ r) (u v : H) :
    0 ≤ (r+1)*‖u‖^2-2*@inner ℝ H _ u v+(r-1)*‖v‖^2 := by
  have h := block_positive r hr hr1 v (-u)
  rw [norm_neg,inner_neg_right,real_inner_comm u v] at h
  linarith

theorem sqrtTwo_sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)

theorem one_le_sqrtTwo : 1 ≤ Real.sqrt 2 := by
  have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
  rw [Real.sqrt_one] at h
  exact h

/-- The actual Hilbert quadratic estimate, not merely its scalar restriction. -/
theorem three_quad (F : Fin 8 → H) :
    diagonalEnergy F ≤ (E1 F+E3 F)/Real.sqrt 2+E2 F := by
  let r := Real.sqrt 2
  have hr : r^2=2 := sqrtTwo_sq
  have hr1 : 1 ≤ r := one_le_sqrtTwo
  have hr0 : 0 < r := by linarith
  have hI := walsh_identity F r
  have h1 : 0 ≤ 2*(r+1)*‖walsh7 F‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ 2*(r-1)*‖walsh5 F‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 := block_positive r hr hr1 (walsh1 F) (walsh6 F)
  have h4 := block_positive_neg r hr hr1 (walsh3 F) (walsh4 F)
  have hD : diagonalEnergy F ≤ r/2*(E1 F+E3 F)+E2 F := by linarith
  have hInv : r/2 = 1/r := by
    apply (eq_div_iff hr0.ne').mpr
    nlinarith
  calc
    _ ≤ r/2*(E1 F+E3 F)+E2 F := hD
    _ = _ := by
      rw [hInv]
      change 1/r*(E1 F+E3 F)+E2 F = (E1 F+E3 F)/r+E2 F
      ring

def HilbertContract (F : Fin 8 → H) : Prop :=
  ∀ v w, ‖F v-F w‖ ≤ (distNat v w:ℝ)

omit [InnerProductSpace ℝ H] in
theorem edge_sq_le (F : Fin 8 → H) (hF : HilbertContract F) (v w : Fin 8)
    (hd : distNat v w = 1) : ‖F v-F w‖^2 ≤ 1 := by
  have h := hF v w
  rw [hd,Nat.cast_one] at h
  nlinarith [norm_nonneg (F v-F w),mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (norm_nonneg (F v-F w)) (by norm_num : (0:ℝ) ≤ 1))]

theorem hilbertValue_le (F : Fin 8 → H) (hF : HilbertContract F) :
    hilbertValue F ≤ Real.sqrt (1+Real.sqrt 2) := by
  have hE1 : E1 F ≤ 4 := by
    unfold E1
    linarith [edge_sq_le F hF 0 4 (by decide), edge_sq_le F hF 1 5 (by decide), edge_sq_le F hF 2 6 (by decide), edge_sq_le F hF 3 7 (by decide)]
  have hE2 : E2 F ≤ 4 := by
    unfold E2
    linarith [edge_sq_le F hF 0 2 (by decide), edge_sq_le F hF 1 3 (by decide), edge_sq_le F hF 4 6 (by decide), edge_sq_le F hF 5 7 (by decide)]
  have hE3 : E3 F ≤ 4 := by
    unfold E3
    linarith [edge_sq_le F hF 0 1 (by decide), edge_sq_le F hF 2 3 (by decide), edge_sq_le F hF 4 5 (by decide), edge_sq_le F hF 6 7 (by decide)]
  have hQ := three_quad F
  let r := Real.sqrt 2
  have hr : r^2=2 := sqrtTwo_sq
  have hr1 : 1 ≤ r := one_le_sqrtTwo
  have hr0 : 0 < r := by linarith
  have hD : diagonalEnergy F ≤ 4*(1+r) := by
    calc
      _ ≤ (E1 F+E3 F)/r+E2 F := hQ
      _ ≤ 8/r+4 := add_le_add (div_le_div_of_nonneg_right (by linarith) hr0.le) hE2
      _ = _ := by field_simp [hr0.ne']; nlinarith
  have hCS : (hilbertValue F)^2 ≤ diagonalEnergy F/4 := by
    unfold hilbertValue diagonalEnergy
    nlinarith [sq_nonneg (‖F 0-F 6‖-‖F 3-F 5‖), sq_nonneg (‖F 0-F 6‖-‖F 1-F 2‖),
      sq_nonneg (‖F 0-F 6‖-‖F 4-F 7‖), sq_nonneg (‖F 3-F 5‖-‖F 1-F 2‖),
      sq_nonneg (‖F 3-F 5‖-‖F 4-F 7‖), sq_nonneg (‖F 1-F 2‖-‖F 4-F 7‖)]
  have hV : 0 ≤ hilbertValue F := by unfold hilbertValue; positivity
  have hSq : (hilbertValue F)^2 ≤ 1+r := by linarith
  simpa only [Real.sqrt_sq hV] using Real.sqrt_le_sqrt hSq

end FarmerJohnson.CubeThree
end

#print axioms FarmerJohnson.CubeThree.scalarSup_exact
#print axioms FarmerJohnson.CubeThree.walsh_identity

#print axioms FarmerJohnson.CubeThree.three_quad
#print axioms FarmerJohnson.CubeThree.hilbertValue_le
