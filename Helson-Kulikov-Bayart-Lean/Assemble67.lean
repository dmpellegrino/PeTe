import Mean67
import Euler67
noncomputable section
namespace Helson
open MvPolynomial Finset Real MeasureTheory AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ} {r : ℝ}

abbrev torusLaw67 (n : ℕ) : Measure (Fin n → UnitAddCircle) := Measure.pi (fun _ : Fin n => haarAddCircle)
def torusSquare67 (P : MvPolynomial (Fin n) ℂ) (x : Fin n → UnitAddCircle) :=
  ‖eval (fun i => unit64 (x i)) P‖^2

theorem large_radial67 (hr : 1 ≤ r) (hu : r < 2) (hm0 : 0 < m) (hm : P.IsHomogeneous m)
    (F : ℝ → Fin n → ℝ → ℝ)
    (cf : ∀ ρ > 0, ∀ j, ContinuousOn (F ρ j) (Set.Icc 0 1))
    (fz : ∀ ρ > 0, ∀ j, F ρ j 0 = 0)
    (da : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (meanPower (torusLaw67 n) r ρ (radialNorm65 P j)) (F ρ j t / (4*t)) t)
    (df : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (F ρ j) (energy (torusLaw67 n) r ρ (radialNorm65 P)
        (fun i => radialNorm65 (pderiv i P) i) j t) t)
    (euler : ∀ ρ > 0, ∑ j, F ρ j 1 = 2*r*m*(∫ x,
      (torusSquare67 P x+ρ)^(r/2-1)*torusSquare67 P x ∂torusLaw67 n)) :
    largeMass64 (2/r-1) m P ≤ 2/r * (haarMass64 r P)^(2/r) := by
  have hr0 := zero_lt_one.trans_le hr
  have hw := (sub_pos.mpr ((one_lt_div hr0).mpr hu)).le
  have hw1 : 2/r-1 ≤ 1 := by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 2) hr]
  have cp : Continuous (torusSquare67 P) :=
    (P.continuous_eval.comp (continuous_pi fun i =>
      (show Continuous unit64 from (fourier 1).continuous).comp (continuous_apply i))).norm.pow 2
  have h := V_radial (torusLaw67 n) hw hw1 (by positivity : 0 < (m:ℝ))
    (polyIndex65 P) (polyCoeff65 P) hr0 hu (torusSquare67 P) cp (fun _ => sq_nonneg _)
    (radialNorm65 P) (fun i => radialNorm65 (pderiv i P) i)
    (radial_cont67 P) (fun i => radial_cont67 _ i)
    (fun _ _ _ => sq_nonneg _) (fun _ _ _ => sq_nonneg _) (edge67 P)
    (fun j _ ht => slice_bound65 hr hu hm j ht.1.le) F cf fz da df euler
  rw [poly_sum65 P (fun a z => V (2/r-1) m a * (‖z‖^2 / d (2/r-1) a))] at h
  simp_rw [torusSquare67,← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
    show 2*(r/2) = r by ring] at h
  exact h
#print axioms large_radial67
end Helson
