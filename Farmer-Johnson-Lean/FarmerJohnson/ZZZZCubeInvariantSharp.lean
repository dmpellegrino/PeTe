import FarmerJohnson.ZZZCubeInvariantExact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Sharpness of the invariant-family theorem on every Hamming cube
with two distinct available coordinates. -/

noncomputable section
open scoped BigOperators

namespace FarmerJohnson.CubeInvariant

theorem diagonal_scalar (a b c d : ℝ) (hab : |a-b| ≤ 1) (hac : |a-c| ≤ 1)
    (hbd : |b-d| ≤ 1) (hcd : |c-d| ≤ 1) : |a-d|+|b-c| ≤ 2 := by
  have h1 := abs_le.mp hab
  have h2 := abs_le.mp hac
  have h3 := abs_le.mp hbd
  have h4 := abs_le.mp hcd
  by_cases ha : a ≤ d <;> by_cases hb : b ≤ c
  · rw [abs_of_nonpos (by linarith : a-d ≤ 0), abs_of_nonpos (by linarith : b-c ≤ 0)]
    linarith
  · rw [abs_of_nonpos (by linarith : a-d ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b-c)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-d), abs_of_nonpos (by linarith : b-c ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ a-d), abs_of_nonneg (by linarith : 0 ≤ b-c)]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_two_flip_upper (i j : ι) (hij : i ≠ j)
    (g : Cube ι → ℝ) (hg : ∀ v w, |g v-g w| ≤ hammingDist v w) :
    (∑ v : Cube ι, |g v-g (flip {i,j} v)|) ≤ (Fintype.card (Cube ι):ℝ) := by
  have hi : i ∉ ({j}:Finset ι) := by simp [hij]
  have hfl : ∀ v : Cube ι, flip {i,j} (flip {i} v) = flip {j} v := by
    intro v
    rw [flip_insert {j} i hi, flip_involutive]
  have hfl2 : ∀ v : Cube ι, flip {i,j} v = flip {i} (flip {j} v) := by
    intro v
    rw [flip_insert {j} i hi, flip_comm]
  have hpoint : ∀ v : Cube ι,
      |g v-g (flip {i,j} v)|+|g (flip {i} v)-g (flip {j} v)| ≤ 2 := by
    intro v
    apply diagonal_scalar
    · simpa [hammingDist_flip] using hg v (flip {i} v)
    · simpa [hammingDist_flip] using hg v (flip {j} v)
    · rw [show flip {i,j} v = flip {j} (flip {i} v) from flip_insert {j} i hi v]
      simpa [hammingDist_flip] using hg (flip {i} v) (flip {j} (flip {i} v))
    · rw [hfl2]
      simpa [hammingDist_flip] using hg (flip {j} v) (flip {i} (flip {j} v))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => hpoint v)
  rw [Finset.sum_add_distrib] at hsum
  have hswap : (∑ v : Cube ι, |g (flip {i} v)-g (flip {j} v)|) =
      ∑ v : Cube ι, |g v-g (flip {i,j} v)| := by
    calc
      _ = ∑ v : Cube ι, (fun u => |g u-g (flip {i,j} u)|) ((flipEquiv {i}) v) := by
        apply Finset.sum_congr rfl
        intro v hv
        change |g (flip {i} v)-g (flip {j} v)| =
          |g (flip {i} v)-g (flip {i,j} (flip {i} v))|
        rw [hfl]
      _ = _ := Equiv.sum_comp (flipEquiv {i}) (fun u => |g u-g (flip {i,j} u)|)
  rw [hswap] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

def twoFlipWeights (i j : ι) (s : Finset ι) : ℝ := if s={i,j} then 1 else 0

theorem twoFlipDenominator_exact (i j : ι) (hij : i ≠ j) :
    invariantDenominator (twoFlipWeights i j) = (Fintype.card (Cube ι):ℝ) := by
  have h₁ : ∀ s, 0 ≤ twoFlipWeights i j s := by
    intro s
    unfold twoFlipWeights
    split <;> norm_num
  have hl := invariantDenominator_ge_signTest (twoFlipWeights i j) h₁
  have hh := signTest_moment_lower ({i,j}:Finset ι)
  rw [Finset.card_pair hij] at hh
  rw [Nat.cast_ofNat, show Real.sqrt ((2:ℝ)/2) = 1 by norm_num, mul_one] at hh
  have heq : (∑ s : Finset ι, twoFlipWeights i j s *
      ∑ v : Cube ι, |signTest v-signTest (flip s v)|) =
      ∑ v : Cube ι, |signTest v-signTest (flip {i,j} v)| := by
    simp [twoFlipWeights]
  rw [heq] at hl
  apply le_antisymm _ (hh.trans hl)
  unfold invariantDenominator
  apply csSup_le
  · exact ⟨_,⟨⟨signTest, signTest_contraction⟩,rfl⟩⟩
  · rintro _ ⟨g,rfl⟩
    simpa [twoFlipWeights] using scalar_two_flip_upper i j hij g.val g.property

def bitValue (b : Bool) : ℝ := if b then 1 else 0

def twoCoordinateMap (i j : ι) (v : Cube ι) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun k => if k=0 then bitValue (v i) else bitValue (v j))

theorem bitValue_sq (a b : Bool) :
    (bitValue a-bitValue b)^2 = if a=b then 0 else 1 := by
  cases a <;> cases b <;> norm_num [bitValue]

omit [Fintype ι] [DecidableEq ι] in
theorem twoCoordinate_norm_sq (i j : ι) (v w : Cube ι) :
    ‖twoCoordinateMap i j v-twoCoordinateMap i j w‖^2 =
      (if v i=w i then 0 else 1)+(if v j=w j then 0 else 1) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change (bitValue (v i)-bitValue (w i))^2+(bitValue (v j)-bitValue (w j))^2 = _
  rw [bitValue_sq,bitValue_sq]

theorem twoCoordinate_contraction (i j : ι) (hij : i ≠ j) (v w : Cube ι) :
    ‖twoCoordinateMap i j v-twoCoordinateMap i j w‖ ≤ hammingDist v w := by
  let D : ℝ := (if v i=w i then 0 else 1)+(if v j=w j then 0 else 1)
  have hsum : D ≤ hammingDist v w := by
    unfold hammingDist
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (s:=({i,j}:Finset ι)) (t:=Finset.univ) (f:=fun k => if v k=w k then (0:ℝ) else 1)
      (Finset.subset_univ _) (fun k _ _ => by change 0 ≤ (if v k=w k then (0:ℝ) else 1); split <;> norm_num)
    simpa [D,Finset.sum_insert (by simp [hij] : i ∉ ({j}:Finset ι))] using h
  have hD : D ≤ D^2 := by
    dsimp [D]
    split <;> split <;> norm_num
  have hD0 : 0 ≤ D := by positivity
  have hnorm : ‖twoCoordinateMap i j v-twoCoordinateMap i j w‖ ≤ D := by
    have hq : ‖twoCoordinateMap i j v-twoCoordinateMap i j w‖^2 = D :=
      twoCoordinate_norm_sq i j v w
    calc
      _ = Real.sqrt D := by rw [← hq, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (D^2) := Real.sqrt_le_sqrt hD
      _ = D := Real.sqrt_sq hD0
  exact hnorm.trans hsum

omit [Fintype ι] in
theorem twoCoordinate_two_flip (i j : ι) (v : Cube ι) :
    ‖twoCoordinateMap i j v-twoCoordinateMap i j (flip {i,j} v)‖ = Real.sqrt 2 := by
  have h := twoCoordinate_norm_sq i j v (flip {i,j} v)
  have hsq : ‖twoCoordinateMap i j v-twoCoordinateMap i j (flip {i,j} v)‖^2 = 2 := by
    rw [h]
    cases hvi : v i <;> cases hvj : v j <;> norm_num [flip,hvi,hvj]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The invariant estimate is attained with constant √2 on every cube
having at least two distinct coordinate indices. -/
theorem invariant_sharp_two_coordinates (i j : ι) (hij : i ≠ j) :
    (∀ v w, ‖twoCoordinateMap i j v-twoCoordinateMap i j w‖ ≤ hammingDist v w) ∧
    (∑ s : Finset ι, twoFlipWeights i j s * ∑ v : Cube ι,
      ‖twoCoordinateMap i j v-twoCoordinateMap i j (flip s v)‖) =
      Real.sqrt 2 * invariantDenominator (twoFlipWeights i j) := by
  refine ⟨twoCoordinate_contraction i j hij,?_⟩
  rw [twoFlipDenominator_exact i j hij]
  simp [twoFlipWeights,twoCoordinate_two_flip,nsmul_eq_mul,mul_comm]

end FarmerJohnson.CubeInvariant
end

#print axioms FarmerJohnson.CubeInvariant.diagonal_scalar
#print axioms FarmerJohnson.CubeInvariant.twoFlipDenominator_exact
#print axioms FarmerJohnson.CubeInvariant.twoCoordinate_contraction
#print axioms FarmerJohnson.CubeInvariant.invariant_sharp_two_coordinates
