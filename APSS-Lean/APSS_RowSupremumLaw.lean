module
public import APSS_RowIndependence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace APSS

/-- Sign invariance of the entire supremum in the symmetrization argument.
The row functions may depend on an arbitrary class of tests T, with joint
measurability of the unsigned supremum assumed. -/
theorem row_signed_supremum_law {Ω ι κ E T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → κ → Ω → E) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun p : ι × κ => X p.1 p.2) μ)
    (f : ι → T → (κ → E) → ℝ)
    (hG : Measurable (fun z : ι → (κ → E) × (κ → E) =>
      sSup (Set.range fun t => ∑ i, (f i t (z i).1 - f i t (z i).2))))
    (σ : ι → Bool) (r : ℝ) :
    (∫ w : Ω × Ω, (sSup (Set.range fun t => ∑ i,
      if σ i then -(f i t (fun j => X i j w.1)-f i t (fun j => X i j w.2))
      else f i t (fun j => X i j w.1)-f i t (fun j => X i j w.2)))^r ∂(μ.prod μ)) =
    ∫ w : Ω × Ω, (sSup (Set.range fun t => ∑ i,
      (f i t (fun j => X i j w.1)-f i t (fun j => X i j w.2))))^r ∂(μ.prod μ) := by
  let R : ι → Ω → κ → E := fun i ω j => X i j ω
  have hR (i : ι) : Measurable (R i) := measurable_pi_iff.mpr (hX i)
  have hRi : iIndepFun R μ := independent_entries_independent_rows μ X hX hind
  let G : (ι → (κ → E) × (κ → E)) → ℝ := fun z =>
    (sSup (Set.range fun t => ∑ i, (f i t (z i).1-f i t (z i).2)))^r
  have hG' : Measurable G := hG.pow measurable_const
  have H := independent_row_swap_integral μ R hR hRi σ G hG'
  have he (w : Ω × Ω) : G (fun i => if σ i then (R i w.2,R i w.1)
      else (R i w.1,R i w.2)) =
      (sSup (Set.range fun t => ∑ i,
      if σ i then -(f i t (fun j => X i j w.1)-f i t (fun j => X i j w.2))
      else f i t (fun j => X i j w.1)-f i t (fun j => X i j w.2)))^r := by
    dsimp [G,R]
    apply congrArg (fun g : T → ℝ => (sSup (Set.range g))^r)
    funext t
    apply Finset.sum_congr rfl
    intro i _
    cases h : σ i <;> simp [neg_sub]
  simp_rw [he] at H
  exact H

#print axioms row_signed_supremum_law
end APSS
