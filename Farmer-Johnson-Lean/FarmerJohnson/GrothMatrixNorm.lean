import FarmerJohnson.FiniteWeakDuality
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The real matrix norm from finite ℓ∞ to finite ℓ₁ is exactly the
bilinear supremum over scalar unit cubes and, more sharply, over sign
vectors. Both directions are proved for an actual continuous linear
operator with Mathlib's operator norm. -/
open scoped BigOperators
namespace FarmerJohnson.GrothTrace
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

def signBit (b : Bool) : ℝ := if b then 1 else -1

def signChoice (x : ℝ) : Bool := decide (0 ≤ x)

theorem signBit_abs (b : Bool) : |signBit b| = 1 := by cases b <;> norm_num [signBit]

theorem signChoice_mul (x : ℝ) : signBit (signChoice x) * x = |x| := by
  by_cases h : 0 ≤ x
  · simp [signChoice,signBit,h,abs_of_nonneg h]
  · simp [signChoice,signBit,h,abs_of_neg (lt_of_not_ge h)]

def matrixBilinear (A : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * α i * β j

def rowApply (A : Matrix I J ℝ) (β : J → ℝ) (i : I) : ℝ :=
  ∑ j, A i j * β j

theorem bilinear_rows (A : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ) :
    matrixBilinear A α β = ∑ i, α i * rowApply A β i := by
  unfold matrixBilinear rowApply
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bilinear_transpose (A : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ) :
    matrixBilinear A α β = matrixBilinear A.transpose β α := by
  unfold matrixBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.transpose_apply]
  ring

theorem bilinear_abs_le_rows (A : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ)
    (ha : ∀ i, |α i| ≤ 1) :
    |matrixBilinear A α β| ≤ ∑ i, |rowApply A β i| := by
  rw [bilinear_rows]
  calc
    _ ≤ ∑ i, |α i * rowApply A β i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)

theorem bilinear_sign_rows (A : Matrix I J ℝ) (β : J → ℝ) :
    matrixBilinear A (fun i => signBit (signChoice (rowApply A β i))) β =
      ∑ i, |rowApply A β i| := by
  rw [bilinear_rows]
  exact Finset.sum_congr rfl fun i _ => signChoice_mul _

def signBilinearValues (A : Matrix I J ℝ) : Set ℝ :=
  Set.range (fun st : (I → Bool) × (J → Bool) =>
    |matrixBilinear A (signBit ∘ st.1) (signBit ∘ st.2)|)

def signBilinearNorm (A : Matrix I J ℝ) : ℝ := sSup (signBilinearValues A)

theorem signBilinearNorm_ge (A : Matrix I J ℝ) (s : I → Bool) (t : J → Bool) :
    |matrixBilinear A (signBit ∘ s) (signBit ∘ t)| ≤ signBilinearNorm A :=
  le_csSup (Set.finite_range _).bddAbove ⟨(s,t),rfl⟩

theorem signBilinearNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ signBilinearNorm A :=
  (abs_nonneg _).trans (signBilinearNorm_ge A (fun _ => true) (fun _ => true))

/-- Any pair of unit-cube vectors is dominated by a pair of actual
sign vectors, by successive exact ℓ₁ dual maximizations. -/
theorem bilinear_abs_le_signNorm (A : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ)
    (ha : ∀ i, |α i| ≤ 1) (hb : ∀ j, |β j| ≤ 1) :
    |matrixBilinear A α β| ≤ signBilinearNorm A := by
  let s : I → Bool := fun i => signChoice (rowApply A β i)
  let t : J → Bool := fun j => signChoice (rowApply A.transpose (signBit ∘ s) j)
  calc
    _ ≤ ∑ i, |rowApply A β i| := bilinear_abs_le_rows A α β ha
    _ = matrixBilinear A (signBit ∘ s) β := (bilinear_sign_rows A β).symm
    _ ≤ |matrixBilinear A.transpose β (signBit ∘ s)| := by
      rw [← bilinear_transpose]
      exact le_abs_self _
    _ ≤ ∑ j, |rowApply A.transpose (signBit ∘ s) j| :=
      bilinear_abs_le_rows A.transpose β (signBit ∘ s) hb
    _ = matrixBilinear A.transpose (signBit ∘ t) (signBit ∘ s) :=
      (bilinear_sign_rows A.transpose _).symm
    _ ≤ |matrixBilinear A (signBit ∘ s) (signBit ∘ t)| := by
      rw [bilinear_transpose]
      exact le_abs_self _
    _ ≤ _ := signBilinearNorm_ge A s t

def unitCubeBilinearValues (A : Matrix I J ℝ) : Set ℝ :=
  Set.range (fun st : {x : I → ℝ // ∀ i, |x i| ≤ 1} × {y : J → ℝ // ∀ j, |y j| ≤ 1} =>
    |matrixBilinear A st.1.val st.2.val|)

theorem unitCubeBilinearNorm_eq_signNorm (A : Matrix I J ℝ) :
    sSup (unitCubeBilinearValues A) = signBilinearNorm A := by
  have hsubset : signBilinearValues A ⊆ unitCubeBilinearValues A := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact ⟨(⟨signBit ∘ s,fun i => (signBit_abs _).le⟩,
      ⟨signBit ∘ t,fun i => (signBit_abs _).le⟩),rfl⟩
  have hb : BddAbove (unitCubeBilinearValues A) := ⟨signBilinearNorm A,by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact bilinear_abs_le_signNorm A s.val t.val s.property t.property⟩
  have hs : (signBilinearValues A).Nonempty := ⟨_,⟨(fun _ => true,fun _ => true),rfl⟩⟩
  apply le_antisymm
  · apply csSup_le (hs.mono hsubset)
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact bilinear_abs_le_signNorm A s.val t.val s.property t.property
  · exact csSup_le_csSup hb hs hsubset

def matrixLinear (A : Matrix I J ℝ) : (J → ℝ) →ₗ[ℝ] PiLp 1 (fun _ : I => ℝ) where
  toFun β := (WithLp.equiv 1 _).symm (rowApply A β)
  map_add' β γ := by
    ext i
    change (∑ j, A i j * (β j+γ j)) = (∑ j, A i j * β j)+(∑ j, A i j * γ j)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c β := by
    ext i
    change (∑ j, A i j * (c*β j)) = c*(∑ j, A i j*β j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

def matrixOperator (A : Matrix I J ℝ) : (J → ℝ) →L[ℝ] PiLp 1 (fun _ : I => ℝ) :=
  LinearMap.toContinuousLinearMap (matrixLinear A)

theorem matrixOperator_norm_apply (A : Matrix I J ℝ) (β : J → ℝ) :
    ‖matrixOperator A β‖ = ∑ i, |rowApply A β i| := by
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem signVector_norm_le (s : J → Bool) : ‖signBit ∘ s‖ ≤ 1 := by
  rw [Pi.norm_def]
  change ((Finset.univ.sup fun b => ‖(signBit ∘ s) b‖₊ : NNReal):ℝ) ≤ ((1:NNReal):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro j _
  change ‖signBit (s j)‖₊ ≤ 1
  exact_mod_cast (show |signBit (s j)| ≤ 1 from (signBit_abs _).le)

/-- Exact operator norm, not just a coordinate-wise upper bound. -/
theorem matrixOperator_norm_eq_signNorm (A : Matrix I J ℝ) :
    ‖matrixOperator A‖ = signBilinearNorm A := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (signBilinearNorm_nonneg A)
    intro β hβ
    rw [matrixOperator_norm_apply,← bilinear_sign_rows]
    exact (le_abs_self _).trans (bilinear_abs_le_signNorm A _ β (fun i => (signBit_abs _).le)
      (fun j => by simpa only [← Real.norm_eq_abs,hβ] using norm_le_pi_norm β j))
  · apply csSup_le
    · exact ⟨_,⟨(fun _ => true,fun _ => true),rfl⟩⟩
    · rintro _ ⟨⟨s,t⟩,rfl⟩
      calc
        _ ≤ ∑ i, |rowApply A (signBit ∘ t) i| := bilinear_abs_le_rows A _ _ (fun i => (signBit_abs _).le)
        _ = ‖matrixOperator A (signBit ∘ t)‖ := (matrixOperator_norm_apply A _).symm
        _ ≤ ‖matrixOperator A‖ * ‖signBit ∘ t‖ := (matrixOperator A).le_opNorm _
        _ ≤ ‖matrixOperator A‖ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (signVector_norm_le t) (norm_nonneg _)

theorem matrixOperator_norm_eq_cubeSup (A : Matrix I J ℝ) :
    ‖matrixOperator A‖ = sSup (unitCubeBilinearValues A) := by
  rw [matrixOperator_norm_eq_signNorm,unitCubeBilinearNorm_eq_signNorm]

end
end FarmerJohnson.GrothTrace
#print axioms FarmerJohnson.GrothTrace.signBit_abs
#print axioms FarmerJohnson.GrothTrace.signChoice_mul
#print axioms FarmerJohnson.GrothTrace.bilinear_rows
#print axioms FarmerJohnson.GrothTrace.bilinear_transpose
#print axioms FarmerJohnson.GrothTrace.bilinear_abs_le_rows
#print axioms FarmerJohnson.GrothTrace.bilinear_sign_rows
#print axioms FarmerJohnson.GrothTrace.signBilinearNorm_ge
#print axioms FarmerJohnson.GrothTrace.signBilinearNorm_nonneg
#print axioms FarmerJohnson.GrothTrace.bilinear_abs_le_signNorm
#print axioms FarmerJohnson.GrothTrace.unitCubeBilinearNorm_eq_signNorm
#print axioms FarmerJohnson.GrothTrace.matrixOperator_norm_apply
#print axioms FarmerJohnson.GrothTrace.signVector_norm_le
#print axioms FarmerJohnson.GrothTrace.matrixOperator_norm_eq_signNorm
#print axioms FarmerJohnson.GrothTrace.matrixOperator_norm_eq_cubeSup
