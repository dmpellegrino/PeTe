import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace FarmerJohnson.DR
variable {n : ℕ}

def outer (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := vecMulVec u u
def quad (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ := u ⬝ᵥ (A *ᵥ u)

theorem det_rank_one_update (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (u : Fin n → ℝ) (c : ℝ) :
    (A + c • outer u).det = A.det * (1+c*quad A⁻¹ u) := by
  letI : DecidableEq (Fin 1) := fun a b => decidableEq_of_subsingleton a b
  have H : c • outer u = replicateCol (Fin 1) (c • u) * replicateRow (Fin 1) u := by
    ext i j
    simp [outer,vecMulVec_apply,Matrix.mul_apply]
    ring
  rw [H,det_add_replicateCol_mul_replicateRow hA]
  congr 1
  rw [det_unique]
  simp only [Fin.default_eq_zero, Matrix.add_apply, one_apply_eq]
  rw [show (replicateRow (Fin 1) u * A⁻¹ * replicateCol (Fin 1) (c • u)) 0 0 =
      u ⬝ᵥ (A⁻¹ *ᵥ (c • u)) from by
        rw [Matrix.mul_assoc,← replicateCol_mulVec,replicateRow_mul_replicateCol_apply]]
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,quad]

theorem det_convex_rank_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (u : Fin n → ℝ) (t : ℝ) (ht : t ≠ 1) :
    ((1-t) • A + t • outer u).det =
      (1-t)^n * A.det * (1+(t/(1-t))*quad A⁻¹ u) := by
  have heq : (1-t) • A + t • outer u =
      (1-t) • (A + (t/(1-t)) • outer u) := by
    rw [smul_add,smul_smul]
    congr 1
    congr 1
    field_simp [sub_ne_zero.mpr (Ne.symm ht)]
  rw [heq,det_smul,Fintype.card_fin,det_rank_one_update A hA]
  ring

theorem quad_inv_le_of_det_max (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : 0 < A.det)
    (u : Fin n → ℝ) (hquad : 0 ≤ quad A⁻¹ u)
    (hmax : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ((1-t) • A + t • outer u).det ≤ A.det) :
    quad A⁻¹ u ≤ 2*(n:ℝ) := by
  let t : ℝ := 1/(2*(n:ℝ))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < t := by dsimp [t]; positivity
  have ht : t ≤ 1/2 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr
    linarith
  have hnt : (n:ℝ)*t = 1/2 := by
    dsimp [t]
    field_simp
    ring
  have hpow : (1:ℝ)/2 ≤ (1-t)^n := by
    have H := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 1-t by linarith) n
    have HH : 1 + (n:ℝ)*((1-t)-1) = 1/2 := by
      rw [show 1-t-1 = -t by ring,mul_neg,hnt]
      ring
    rwa [HH] at H
  have H := hmax t hpos.le (by linarith)
  rw [det_convex_rank_one A (isUnit_iff_ne_zero.mpr hA.ne') u t (by linarith)] at H
  have H' : (1-t)^n * (1+(t/(1-t))*quad A⁻¹ u) ≤ 1 := by
    apply (mul_le_mul_right hA).mp
    calc
      _ = (1-t)^n * A.det * (1+(t/(1-t))*quad A⁻¹ u) := by ring
      _ ≤ _ := by simpa only [one_mul] using H
  have hcross : 0 ≤ 1+(t/(1-t))*quad A⁻¹ u :=
    add_nonneg zero_le_one (mul_nonneg (div_nonneg hpos.le (by linarith)) hquad)
  have H'' := (mul_le_mul_of_nonneg_right hpow hcross).trans H'
  have hmul : t * quad A⁻¹ u ≤ 1-t := by
    have hh : (t/(1-t))*quad A⁻¹ u ≤ 1 := by linarith
    rwa [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 1-t by linarith),one_mul] at hh
  have H''' : t * quad A⁻¹ u ≤ t * (2*(n:ℝ)) := by
    have ht2 : t*(2*(n:ℝ)) = 1 := by dsimp [t]; field_simp
    rw [ht2]
    linarith
  exact (mul_le_mul_left hpos).mp H'''

#print axioms FarmerJohnson.DR.det_rank_one_update
#print axioms FarmerJohnson.DR.det_convex_rank_one
#print axioms FarmerJohnson.DR.quad_inv_le_of_det_max
end FarmerJohnson.DR
