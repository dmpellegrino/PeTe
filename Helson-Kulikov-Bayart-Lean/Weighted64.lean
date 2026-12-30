import Boundary64
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Finset
variable {n m : ℕ} {r : ℝ}

theorem sample_constant64 : 0 < sampleConstant63 ∧ sampleConstant63 ≤ 1/4 := by
  have h := multiplierConstant_pos
  unfold sampleConstant63
  exact ⟨by positivity,min_le_left _ _⟩

theorem weighted_path64 (hr : 1 ≤ r) (hu : r < 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    weightedSum64 (2/r-1) P ≤ exp (2*multiplierConstant) * (torusMass64 r P)^(2/r) := by
  have hr0 := zero_lt_one.trans_le hr
  have ha : 1 < 2/r := (one_lt_div hr0).mpr hu
  have he : r*(2/r) = 2 := mul_div_cancel₀ _ hr0.ne'
  by_cases hP : P = 0
  · have ht : 0 ≤ torusMass64 r P := integral_nonneg (polynomial_nonneg r P)
    rw [show weightedSum64 (2/r-1) P = 0 by simp [hP,weightedSum64]]
    positivity
  rw [← final_mass64 hr ha he]
  exact endpoint_limit63 hr ha he P hm hP (boundary_limit64 hr P)

def coeffMass64 (w : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n →₀ ℕ) :=
  ‖coeff j P‖^2 / d w (fun i => j i)

def largeMass64 (w : ℝ) (m : ℕ) (P : MvPolynomial (Fin n) ℂ) :=
  ∑ j ∈ P.support, V w m (fun i => j i) * coeffMass64 w P j

theorem degree64 (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    {j : Fin n →₀ ℕ} (hj : j ∈ P.support) : (∑ i, (j i : ℝ)) = m := by
  have e : j.degree = m := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hj) (hm.coeff_eq_zero h)
  rw [← Nat.cast_sum,← e,Finsupp.degree]
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)

theorem reduction64 (hr : 1 ≤ r) (hu : r < 2) (hm0 : 0 < m)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    let w := 2/r-1
    (∑ j ∈ P.support, coeffMass64 w P j) ≤
      (largeMass64 w m P + exp (2*multiplierConstant) * (torusMass64 r P)^(2/r)) /
      (min (1/2 : ℝ) (exp (-2*loss sampleConstant63)) * (m:ℝ)^(w/2)) := by
  intro w
  have hr0 := zero_lt_one.trans_le hr
  have hw : 0 < w := sub_pos.mpr ((one_lt_div hr0).mpr hu)
  have hwu : w ≤ 1 := by unfold w; linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) hr]
  have hb (k : ℕ) : 0 ≤ b w k := le_trans (by positivity) (lower hw.le hwu k)
  have h0 : 0 < (m : ℝ) := by positivity
  apply combine P.support (coeffMass64 w P) (fun j => V w m (fun i => j i))
    (fun j => W w sampleConstant63 (fun i => j i)) (by positivity) _ _ le_rfl (weighted_path64 hr hu P hm)
  · intro j _
    exact div_nonneg (sq_nonneg _) (prod_nonneg fun i _ => hb _)
  intro j hj
  rcases lt_or_ge (M m (fun i => j i)) (m/2 : ℝ) with h|h
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (m:ℝ)^(w/2))).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact (large hw.le hwu _ h0 (degree64 P hm hj) h).trans (le_add_of_nonneg_right (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (m:ℝ)^(w/2))).trans ?_
  refine (W_lower hw hwu sample_constant64.1 (by linarith [sample_constant64.2]) h0 _ h).trans ?_
  exact le_add_of_nonneg_left (div_nonneg (sum_nonneg fun i _ => mul_nonneg (by positivity) (hb _)) h0.le)

#print axioms weighted_path64
#print axioms reduction64
end Helson
