import RadialIndex65
import Partial65
import HaarSlice65
noncomputable section
namespace Helson
open MvPolynomial Finset Real MeasureTheory AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ} {r t : ℝ}

theorem radial_slice65 (hm : P.IsHomogeneous m) (j : Fin n) (ht : 0 ≤ t) (w : ℝ) :
    slice w (polyIndex65 P) (polyCoeff65 P) j t =
      let Q := slicePoly65 (pderiv j P) j (↑(√t) : ℂ)
      ∑ a ∈ Q.support, coeffMass64 w Q a := by
  dsimp only
  rw [slice_weighted65 (hm.pderiv (i := j)),partial_support65,sum_image (partial_inj65 P j)]
  unfold slice
  rw [poly_sum65 P (fun a z => radial (a j) t * (‖z‖^2 / deleted w j a))]
  let f := fun a : Fin n →₀ ℕ => radial (a j) t * (‖coeff a P‖^2 / deleted w j a)
  trans ∑ a ∈ P.support.filter (fun a => a j ≠ 0), f a
  · symm
    apply sum_subset (filter_subset _ _)
    intro a ha h
    have e : a j = 0 := by simpa [ha] using h
    simp [f,radial,e]
  apply sum_congr rfl
  intro a ha
  rw [partial_coeff65 P j (mem_filter.mp ha).2,deleted65,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt ht]
  simp only [f,radial,Finsupp.tsub_apply,Finsupp.single_eq_same]
  ring

def radialNorm65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ)
    (x : Fin n → UnitAddCircle) :=
  ‖eval (Function.update (fun i => unit64 (x i)) j ((↑(√t):ℂ)*unit64 (x j))) P‖^2

theorem slice_bound65 (hr : 1 ≤ r) (hu : r < 2) (hm : P.IsHomogeneous m)
    (j : Fin n) (ht : 0 ≤ t) :
    slice (2/r-1) (polyIndex65 P) (polyCoeff65 P) j t ≤
      (∫ x, (radialNorm65 (pderiv j P) j t x)^(r/2)
        ∂Measure.pi (fun _ => haarAddCircle))^(2/r) := by
  rw [radial_slice65 hm j ht]
  refine le_trans (contract65 hr hu _) (le_of_eq ?_)
  rw [haar_slice65 hr (hm.pderiv (i := j))]
  simp_rw [radialNorm65,← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
    show 2*(r/2) = r by ring]
#print axioms radial_slice65
#print axioms slice_bound65
end Helson
