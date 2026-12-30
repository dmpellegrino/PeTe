import Averaged62
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real Set
variable {n m : ℕ} {r p : ℝ}

def pathRate63 (r : ℝ) (a : Fin n →₀ ℕ) (t : ℝ) :=
  ell (sampleRate t) (fun j => a j) / (2*r*t^2)

def pathWeight63 (r p : ℝ) (a : Fin n →₀ ℕ) :=
  exp (∫ t in (1:ℝ)..p, pathRate63 r a t)

def path63 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) (p : ℝ) :=
  multiSymbol62 (pathWeight63 r p) P

theorem path63_coeff (r p : ℝ) (P : MvPolynomial (Fin n) ℂ) (a : Fin n →₀ ℕ) :
    coeff a (path63 r P p) =
      (Real.exp (∫ t in (1:ℝ)..p, ell (sampleRate t) (fun j => a j) / (2*r*t^2)) : ℂ) *
        coeff a P := by
  rw [path63,multiSymbol62,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [MvPolynomial.not_mem_support_iff.mp h,mul_zero]

theorem path63_support (r p : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    (path63 r P p).support = P.support := by
  ext a
  simp [MvPolynomial.mem_support_iff,path63_coeff,Real.exp_ne_zero]

theorem path63_homogeneous (r p : ℝ) {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m) :
    (path63 r P p).IsHomogeneous m := by
  intro a ha
  apply hm
  rw [← MvPolynomial.mem_support_iff,← path63_support r p P]
  exact MvPolynomial.mem_support_iff.mpr ha

theorem path63_one (r : ℝ) (P : MvPolynomial (Fin n) ℂ) : path63 r P 1 = P := by
  ext a
  simp [path63_coeff]

theorem avg_cont63 (l : List ℝ) (f : ℝ → ℝ) : Continuous (fun t => avg t l f) := by
  induction l generalizing f with
  | nil => simp [avg,continuous_const]
  | cons a l ih =>
    simp only [avg]
    exact ((continuous_const.sub continuous_id).mul (ih f)).add
      (continuous_id.mul (ih (fun y => f (a+y))))

theorem ell_cont63 (a : Fin n →₀ ℕ) :
    Continuous (fun t => ell (sampleRate t) (fun j => a j)) := by
  have c : Continuous sampleRate := by unfold sampleRate; fun_prop
  exact (avg_cont63 _ _).comp c

theorem pathWeight63_deriv (hr : 1 ≤ r) (hp : 1 < p) (a : Fin n →₀ ℕ) :
    HasDerivAt (fun t => pathWeight63 r t a) (pathWeight63 r p a * pathRate63 r a p) p := by
  have hr0 : 0 < r := by linarith
  have c : Continuous (fun t : ℝ => 2*r*t^2) := by fun_prop
  have h : ContinuousOn (pathRate63 r a) (Ioi 0) :=
    (ell_cont63 a).continuousOn.div c.continuousOn (by
      intro x hx
      have hx0 : 0 < x := hx
      positivity)
  have hi : IntervalIntegrable (pathRate63 r a) volume 1 p :=
    ContinuousOn.intervalIntegrable_of_Icc hp.le
      (h.mono (fun _ hx => lt_of_lt_of_le zero_lt_one hx.1))
  have hm : Measurable (pathRate63 r a) := (ell_cont63 a).measurable.div c.measurable
  exact (intervalIntegral.integral_hasDerivAt_right hi
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (h.continuousAt (Ioi_mem_nhds (zero_lt_one.trans hp)))).exp

theorem path63_deriv (hr : 1 ≤ r) (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ)
    (y : Fin n → ℂ) :
    HasDerivAt (fun t => eval y (path63 r P t))
      (((1/(2*r*p^2):ℝ):ℂ) * eval y (weightedOp62 p (path63 r P p))) p := by
  have he (t : ℝ) := multi_eval62 (pathWeight63 r t) P y
  change HasDerivAt (fun t => eval y (multiSymbol62 (pathWeight63 r t) P)) _ _
  simp_rw [he]
  rw [weightedOp62,multi_eval62,path63_support,Finset.mul_sum]
  refine HasDerivAt.sum ?_
  intro a _
  have h := (pathWeight63_deriv hr hp a).ofReal_comp.mul_const
    (eval y (monomial a (coeff a P)))
  convert h using 1
  rw [path63_coeff,eval_monomial,eval_monomial]
  unfold pathWeight63 pathRate63
  push_cast
  ring

#print axioms path63_homogeneous
#print axioms path63_deriv
end Helson
