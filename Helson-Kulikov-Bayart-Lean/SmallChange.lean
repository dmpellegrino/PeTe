import MazurReverse
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def dropTime (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (t : ℝ) :=
  exp (-(exp (-t))) * (1-(poissonPair p κ P (exp (-t))).re)

theorem small_change (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (T : ℝ) :
    IntegrableOn (dropTime p κ P) (Ici T) ∧
    (∫ s in Ioc 0 (exp (-T)), logIntegrand p κ P s) = ∫ t in Ici T, dropTime p κ P t := by
  let f := fun t : ℝ => exp (-t)
  have hd : ∀ t ∈ Ici T, HasDerivWithinAt f (-exp (-t)) (Ici T) t := by
    intro t _
    simpa [f] using ((hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s := Ici T))
  have hi : InjOn f (Ici T) := fun _ _ _ _ h => neg_injective (exp_injective h)
  have him : f '' Ici T = Ioc 0 (exp (-T)) := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨exp_pos _,exp_le_exp.mpr (neg_le_neg ht)⟩
    intro hs
    refine ⟨-log s,?_,?_⟩
    · exact le_neg.mpr ((log_le_iff_le_exp hs.1).mpr hs.2)
    simp [f,exp_log hs.1]
  have eq : (fun t => |-exp (-t)| • logIntegrand p κ P (f t)) = dropTime p κ P := by
    funext t
    rw [abs_neg,abs_of_pos (exp_pos _),smul_eq_mul]
    unfold logIntegrand dropTime f
    field_simp
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hd hi
    (logIntegrand p κ P)
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd hi (logIntegrand p κ P)
  rw [him,eq] at h e
  exact ⟨h.mp ((log_representation hp hk P hn).1.mono_set fun _ hs => hs.1),e⟩

#print axioms small_change
end Helson
