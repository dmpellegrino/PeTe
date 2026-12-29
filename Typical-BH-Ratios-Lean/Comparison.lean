import SlepianCov
open MeasureTheory ProbabilityTheory Real
namespace TypicalBH
noncomputable section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {M : ℕ}

def comparator (δ : ℝ) (Z : Option (Fin M) → Ω' → ℝ) (i : Fin M) (w : Ω') :=
  √δ * Z none w + √(1-δ) * Z (some i) w

theorem compareCommon (X : Fin M → Ω → ℝ) (Z : Option (Fin M) → Ω' → ℝ)
    (hX : HasGaussianLaw (fun w i => X i w) P)
    (hZ : HasGaussianLaw (fun w i => Z i w) Q)
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (x0 : ∀ i, ∫ w, X i w ∂P = 0) (z0 : ∀ i, ∫ w, Z i w ∂Q = 0)
    (x2 : ∀ i, ∫ w, X i w ^ 2 ∂P = 1)
    (z2 : ∀ i j, (∫ w, Z i w * Z j w ∂Q) = if i = j then 1 else 0)
    {δ h : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hc : ∀ i j, i ≠ j → (∫ w, X i w * X j w ∂P) ≤ δ)
    : P.real {w | (⨆ i, X i w) ≤ h} ≤
      Q.real {w | ∀ i, comparator δ Z i w ≤ h} := by
  let Y := comparator δ Z
  let proj : Option (Fin M) → (Option (Fin M) → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hy : HasGaussianLaw (fun w i => Y i w) Q :=
    hZ.map_fun (ContinuousLinearMap.pi (fun i : Fin M =>
      √δ • proj none + √(1-δ) • proj (some i)))
  have my (i : Fin M) : Measurable (Y i) := by unfold Y comparator; fun_prop
  have iz (i j : Option (Fin M)) : Integrable (fun w => Z i w * Z j w) Q :=
    (hZ.eval i).memLp_two.integrable_mul (hZ.eval j).memLp_two
  have y0 (i : Fin M) : ∫ w, Y i w ∂Q = 0 := by
    unfold Y comparator
    rw [integral_add ((hZ.eval none).integrable.const_mul _) ((hZ.eval (some i)).integrable.const_mul _),
      integral_const_mul, integral_const_mul, z0, z0]
    ring
  have yy (i j : Fin M) : (∫ w, Y i w * Y j w ∂Q) = δ + (1-δ) * (if i = j then 1 else 0) := by
    have eq (w : Ω') : Y i w * Y j w =
        (δ * (Z none w * Z none w) + √δ * √(1-δ) * (Z none w * Z (some j) w)) +
        (√δ * √(1-δ) * (Z (some i) w * Z none w) + (1-δ) * (Z (some i) w * Z (some j) w)) := by
      unfold Y comparator
      have e := sq_sqrt hd.le
      have f := sq_sqrt (show 0 ≤ 1 - δ by linarith)
      linear_combination (Z none w * Z none w) * e + (Z (some i) w * Z (some j) w) * f
    simp_rw [eq]
    rw [integral_add (((iz none none).const_mul _).fun_add ((iz none (some j)).const_mul _))
      (((iz (some i) none).const_mul _).fun_add ((iz (some i) (some j)).const_mul _)),
      integral_add ((iz none none).const_mul _) ((iz none (some j)).const_mul _),
      integral_add ((iz (some i) none).const_mul _) ((iz (some i) (some j)).const_mul _)]
    simp [integral_const_mul, z2]
  have hv (i : Fin M) : (∫ w, X i w ^ 2 ∂P) = ∫ w, Y i w ^ 2 ∂Q := by
    rw [x2]; simp only [sq, yy, if_true]; ring
  have cov (i j : Fin M) (hne : i ≠ j) :
      (∫ w, X i w * X j w ∂P) ≤ ∫ w, Y i w * Y j w ∂Q := by
    simpa [yy, hne] using hc i j hne
  have hs := slepianCovariance X Y hX hy x0 y0
    (fun i j => (hX.eval i).memLp_two.integrable_mul (hX.eval j).memLp_two)
    (fun i j => (hy.eval i).memLp_two.integrable_mul (hy.eval j).memLp_two) hv cov mx my h
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine hs.trans (measure_mono ?_)
  intro w hw i
  exact (le_ciSup (Set.finite_range (fun j => Y j w)).bddAbove i).trans hw
#print axioms compareCommon

theorem compare36 (X : Fin M → Ω → ℝ) (Z : Option (Fin M) → Ω' → ℝ)
    (hX : HasGaussianLaw (fun w i => X i w) P)
    (hZ : HasGaussianLaw (fun w i => Z i w) Q)
    (mx : ∀ i, Measurable (X i)) (mz : ∀ i, Measurable (Z i))
    (x0 : ∀ i, ∫ w, X i w ∂P = 0) (z0 : ∀ i, ∫ w, Z i w ∂Q = 0)
    (x2 : ∀ i, ∫ w, X i w ^ 2 ∂P = 1)
    (z2 : ∀ i j, (∫ w, Z i w * Z j w ∂Q) = if i = j then 1 else 0)
    {L δ h q : ℝ} (hL : 1000 ≤ L) (hM : exp L ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/1024) (hh : h ≤ 127/100 * √L)
    (hc : ∀ i j, i ≠ j → (∫ w, X i w * X j w ∂P) ≤ δ)
    (hch : ∀ t : ℝ, 0 < t → Q.real {w | Z none w ≤ -t} ≤ exp (-(t^2)/2))
    (hq : q ≤ 1)
    (hprod : Q.real {w | ∀ i : Fin M, Z (some i) w ≤ 13/10 * √L} = (1-q)^M)
    (hm : let x := 13/10 * √L
          x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤ q) :
    P.real {w | (⨆ i, X i w) ≤ h} ≤ exp (-(L / (3200*δ))) + exp (-exp (3*L/20)) := by
  refine lemma36Reduction (Z none) (fun i => Z (some i)) hL hM hd hd' hh ?_ hch hq hprod hm
  exact compareCommon X Z hX hZ mx mz x0 z0 x2 z2 hd (by linarith) hc
#print axioms compare36
end
end TypicalBH

