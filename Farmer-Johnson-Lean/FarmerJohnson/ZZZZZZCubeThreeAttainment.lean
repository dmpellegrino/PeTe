import FarmerJohnson.ZZZZZCubeThree
import Mathlib.Data.Fin.VecNotation

/-! The explicit real three-dimensional Hilbert-space extremizer for
the four-pair test on the Hamming cube from Appendix A. -/
noncomputable section
namespace FarmerJohnson.CubeThree

def coeffA : ℝ := Real.sqrt ((2+Real.sqrt 2)/8)
def coeffB : ℝ := Real.sqrt (Real.sqrt 2/8)
def coeffC : ℝ := Real.sqrt ((2-Real.sqrt 2)/8)

theorem sqrtTwo_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [sqrtTwo_sq, Real.sqrt_nonneg 2]

theorem coeffA_sq : coeffA^2=(2+Real.sqrt 2)/8 := by
  unfold coeffA
  exact Real.sq_sqrt (by positivity)

theorem coeffB_sq : coeffB^2=Real.sqrt 2/8 := by
  unfold coeffB
  exact Real.sq_sqrt (by positivity)

theorem coeffC_sq : coeffC^2=(2-Real.sqrt 2)/8 := by
  unfold coeffC
  exact Real.sq_sqrt (by linarith [sqrtTwo_lt_two])

theorem coeffAC : coeffA*coeffC=Real.sqrt 2/8 := by
  have hA : 0 ≤ coeffA := Real.sqrt_nonneg _
  have hC : 0 ≤ coeffC := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (mul_nonneg hA hC) (by positivity)).mp
  rw [mul_pow, coeffA_sq, coeffC_sq]
  nlinarith [sqrtTwo_sq]

def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x,y,z]

theorem vec3_sub_sq (x y z x' y' z' : ℝ) :
    ‖vec3 x y z-vec3 x' y' z'‖^2 = (x-x')^2+(y-y')^2+(z-z')^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

/-- The eight vertex values of the manuscript's parity-swapped map,
listed in binary order 000,001,010,011,100,101,110,111. -/
def extremizer : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 coeffA coeffB coeffC,
    vec3 coeffC coeffB (-coeffA),
    vec3 coeffC (-coeffB) coeffA,
    vec3 coeffA (-coeffB) (-coeffC),
    vec3 (-coeffC) coeffB coeffA,
    vec3 (-coeffA) coeffB (-coeffC),
    vec3 (-coeffA) (-coeffB) coeffC,
    vec3 (-coeffC) (-coeffB) (-coeffA)]

set_option maxRecDepth 20000 in
theorem distNat_zero_iff : ∀ v w : Fin 8, distNat v w=0 ↔ v=w := by decide

set_option maxRecDepth 20000 in
theorem distNat_path_step :
    ∀ v w : Fin 8, v≠w → ∃ u : Fin 8, distNat v u=1 ∧ distNat u w+1=distNat v w := by
  decide

set_option maxHeartbeats 1000000 in
theorem extremizer_edge_sq (v w : Fin 8) (h : distNat v w=1) :
    ‖extremizer v-extremizer w‖^2=1 := by
  fin_cases v <;> fin_cases w <;>
    norm_num [distNat,Nat.testBit,Nat.shiftRight_eq_div_pow] at h
  all_goals norm_num [extremizer,vec3_sub_sq]
  all_goals nlinarith [coeffA_sq,coeffB_sq,coeffC_sq,coeffAC]

theorem extremizer_edge_norm (v w : Fin 8) (h : distNat v w=1) :
    ‖extremizer v-extremizer w‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [extremizer_edge_sq v w h]
  norm_num

/-- Every cube distance is realized by an edge path, so the sharp edge
bound gives a contraction on the whole cube. -/
theorem extremizer_contraction : HilbertContract extremizer := by
  have hall : ∀ n : ℕ, ∀ v w : Fin 8, distNat v w=n →
      ‖extremizer v-extremizer w‖ ≤ (n:ℝ) := by
    intro n
    induction n with
    | zero =>
      intro v w h
      have he := (distNat_zero_iff v w).mp h
      subst w
      simp
    | succ n ih =>
      intro v w h
      have hne : v≠w := by
        intro he
        have hz := (distNat_zero_iff v w).mpr he
        omega
      obtain ⟨u,hu,huw⟩ := distNat_path_step v w hne
      have hstep : distNat u w=n := by omega
      calc
        _ ≤ ‖extremizer v-extremizer u‖+‖extremizer u-extremizer w‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1+(n:ℝ) := add_le_add (le_of_eq (extremizer_edge_norm v u hu)) (ih u w hstep)
        _ = _ := by rw [Nat.cast_succ]; ring
  intro v w
  exact hall _ v w rfl

theorem extremizer_diagonal_06 :
    ‖extremizer 0-extremizer 6‖=Real.sqrt (1+Real.sqrt 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  change ‖vec3 coeffA coeffB coeffC-vec3 (-coeffA) (-coeffB) coeffC‖^2=1+Real.sqrt 2
  rw [vec3_sub_sq]
  nlinarith [coeffA_sq,coeffB_sq]

theorem extremizer_diagonal_35 :
    ‖extremizer 3-extremizer 5‖=Real.sqrt (1+Real.sqrt 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  change ‖vec3 coeffA (-coeffB) (-coeffC)-vec3 (-coeffA) coeffB (-coeffC)‖^2=1+Real.sqrt 2
  rw [vec3_sub_sq]
  nlinarith [coeffA_sq,coeffB_sq]

theorem extremizer_diagonal_12 :
    ‖extremizer 1-extremizer 2‖=Real.sqrt (1+Real.sqrt 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  change ‖vec3 coeffC coeffB (-coeffA)-vec3 coeffC (-coeffB) coeffA‖^2=1+Real.sqrt 2
  rw [vec3_sub_sq]
  nlinarith [coeffA_sq,coeffB_sq]

theorem extremizer_diagonal_47 :
    ‖extremizer 4-extremizer 7‖=Real.sqrt (1+Real.sqrt 2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  change ‖vec3 (-coeffC) coeffB coeffA-vec3 (-coeffC) (-coeffB) (-coeffA)‖^2=1+Real.sqrt 2
  rw [vec3_sub_sq]
  nlinarith [coeffA_sq,coeffB_sq]

/-- The sharp Hilbert value is attained by the explicit contraction. -/
theorem extremizer_value : hilbertValue extremizer = Real.sqrt (1+Real.sqrt 2) := by
  unfold hilbertValue
  rw [extremizer_diagonal_06,extremizer_diagonal_35,extremizer_diagonal_12,extremizer_diagonal_47]
  ring

theorem hilbertSup_exact :
    sSup (Set.range (fun F : {F : Fin 8 → EuclideanSpace ℝ (Fin 3) // HilbertContract F} =>
      hilbertValue F.val)) = Real.sqrt (1+Real.sqrt 2) := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨⟨extremizer,extremizer_contraction⟩,extremizer_value⟩,by
    rintro _ ⟨F,rfl⟩
    exact hilbertValue_le F.val F.property⟩

end FarmerJohnson.CubeThree
end

#print axioms FarmerJohnson.CubeThree.coeffAC
#print axioms FarmerJohnson.CubeThree.extremizer_edge_sq
#print axioms FarmerJohnson.CubeThree.extremizer_contraction
#print axioms FarmerJohnson.CubeThree.extremizer_value
#print axioms FarmerJohnson.CubeThree.hilbertSup_exact
