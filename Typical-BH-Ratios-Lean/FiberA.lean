import SmallEvent
namespace TypicalBH
open MeasureTheory Real Radial Torus
variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {μ : Measure Ω} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integrateFiber {E : Set (Ω × V)} (he : MeasurableSet E)
    {B : Set Ω} (hb : MeasurableSet B) (sub : ∀ p ∈ E, p.1 ∈ B)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ u, ν.real (Prod.mk u ⁻¹' E) ≤ c) :
    (μ.prod ν).real E ≤ c * μ.real B := by
  have h : (μ.prod ν) E ≤ ∫⁻ u, B.indicator (fun _ => ENNReal.ofReal c) u ∂μ := by
    rw [Measure.prod_apply he]
    apply lintegral_mono
    intro u
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem hu]
      simpa [Measure.real] using ENNReal.ofReal_le_ofReal (hf u)
    · have hz : Prod.mk u ⁻¹' E = ∅ :=
        Set.eq_empty_of_forall_notMem fun v hv => hu (sub (u,v) hv)
      simp [hz, hu]
  rw [lintegral_indicator hb, setLIntegral_const] at h
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (by finiteness) h

theorem jointSmall {n m : ℕ} {Λ Γ : Finset (Fin n → ℕ)} [Nonempty ↥Γ]
    (a : Ω × Coeff Γ → ↥Λ → ℂ) (h : Ω → T n → ℂ)
    (ha : ∀ u b z, poly Λ (a (u,b)) z = h u z + poly Γ (coeffs b) z)
    (hm : 0 < m) (hn : 3 ≤ (Λ.card : ℝ)) (hd : (Λ.card:ℝ)^(1/(m:ℝ)) ≤ 2)
    (hg : (Γ.card:ℝ) = (Λ.card:ℝ)-2)
    {B : Set Ω} (hb : MeasurableSet B)
    (E : Set (Ω × Coeff Γ)) (he : MeasurableSet E)
    (sub : ∀ p ∈ E, p.1 ∈ B ∧ 1 < ratio m (a p) ∧ energy (a p) ≤ 2*Λ.card) :
    (μ.prod (gaussian (Coeff Γ))).real E ≤
      exp (-(exp (-12)/3 * (Λ.card:ℝ))) * μ.real B := by
  apply integrateFiber he hb (fun p hp => (sub p hp).1) (by positivity)
  intro u
  exact (measureReal_mono (fun b hb => (sub (u,b) hb).2)).trans
    ((smallFiber (fun b => a (u,b)) (h u) (ha u) hm hn hg).trans (caseThreeConditional hn hd))
#print axioms integrateFiber
#print axioms jointSmall
end TypicalBH

