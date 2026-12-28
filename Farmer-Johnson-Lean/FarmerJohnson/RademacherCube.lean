import FarmerJohnson.RademacherFirstMoment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! Identification of recursive Rademacher expectations with the uniform
finite probability space of all sign vectors. -/
open scoped BigOperators
namespace FarmerJohnson.Rademacher
noncomputable section

def sign (b : Bool) : ℝ := if b then 1 else -1

def signedSum {n : ℕ} (a : Fin n → ℝ) (v : Fin n → Bool) : ℝ :=
  ∑ i, sign (v i) * a i

def cubeAverage {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∑ v : Fin n → Bool, f (signedSum a v)

theorem signedSum_cons {n : ℕ} (a : Fin (n+1) → ℝ) (b : Bool) (v : Fin n → Bool) :
    signedSum a (Fin.cons b v) = sign b * a 0 + signedSum (fun i => a i.succ) v := by
  unfold signedSum
  rw [Fin.sum_univ_succ]
  simp

theorem cubeSum_cons {n : ℕ} (a : Fin (n+1) → ℝ) (f : ℝ → ℝ) :
    (∑ v : Fin (n+1) → Bool, f (signedSum a v)) =
     (∑ v : Fin n → Bool, f (a 0 + signedSum (fun i => a i.succ) v)) +
     (∑ v : Fin n → Bool, f (-a 0 + signedSum (fun i => a i.succ) v)) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  calc
    _ = ∑ v : Bool × (Fin n → Bool), f (signedSum a (E v)) :=
      (Equiv.sum_comp E (fun v => f (signedSum a v))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      change (∑ v : Fin n → Bool, f (signedSum a (Fin.cons true v))) +
        (∑ v : Fin n → Bool, f (signedSum a (Fin.cons false v))) = _
      simp [signedSum_cons, sign]

theorem average_eq_cubeAverage {n : ℕ} (a : Fin n → ℝ) (f : ℝ → ℝ) :
    average (List.ofFn a) f = cubeAverage a f := by
  induction n generalizing f with
  | zero =>
    simp [average, cubeAverage, signedSum, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, average]
    rw [ih (fun i => a i.succ) (fun x => f (a 0+x)),
        ih (fun i => a i.succ) (fun x => f (-a 0+x))]
    unfold cubeAverage
    rw [cubeSum_cons, pow_succ]
    field_simp

theorem second_fin_eq {n : ℕ} (a : Fin n → ℝ) :
    second (List.ofFn a) = ∑ i, a i ^ 2 := by
  rw [second_exact, List.map_ofFn, List.sum_ofFn]
  rfl

theorem cube_first_lower {n : ℕ} (a : Fin n → ℝ) :
    Real.sqrt (∑ i, a i^2) / Real.sqrt 3 ≤ cubeAverage a abs := by
  have h := first_lower (List.ofFn a)
  rwa [second_fin_eq, first, average_eq_cubeAverage] at h

theorem cube_first_upper {n : ℕ} (a : Fin n → ℝ) :
    cubeAverage a abs ≤ Real.sqrt (∑ i, a i^2) := by
  have h := first_upper (List.ofFn a)
  rwa [second_fin_eq, first, average_eq_cubeAverage] at h

end
end FarmerJohnson.Rademacher

#print axioms FarmerJohnson.Rademacher.signedSum_cons
#print axioms FarmerJohnson.Rademacher.cubeSum_cons
#print axioms FarmerJohnson.Rademacher.average_eq_cubeAverage
#print axioms FarmerJohnson.Rademacher.second_fin_eq
#print axioms FarmerJohnson.Rademacher.cube_first_lower
#print axioms FarmerJohnson.Rademacher.cube_first_upper
