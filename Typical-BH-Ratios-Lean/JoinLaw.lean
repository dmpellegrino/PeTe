import RadialLaw
namespace TypicalBH.Radial
open MeasureTheory ProbabilityTheory Complex
open scoped Real RealInnerProductSpace
noncomputable section
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
set_option backward.isDefEq.respectTransparency false

lemma planeGaussian : Small.complexGaussian = gaussian ℂ := by
  unfold Small.complexGaussian gaussian law gaussianWeight
  rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
  norm_num

theorem joinLaw (f : (ℂ × ℂ) × V → W) (g : W → V) (p q : W → ℂ)
    (hf : Measurable f)
    (hi : ∀ x t, ⟪f x, t⟫ = ⟪x.1.1, p t⟫ + ⟪x.1.2, q t⟫ + ⟪x.2, g t⟫)
    (hn : ∀ t, ‖t‖^2 = ‖p t‖^2 + ‖q t‖^2 + ‖g t‖^2) :
    ((Small.complexGaussian.prod Small.complexGaussian).prod (gaussian V)).map f = gaussian W := by
  rw [planeGaussian]
  apply Measure.ext_of_charFun
  funext t
  rw [gaussCF, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  simp only [hi, ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : ℂ × ℂ => Complex.exp (↑⟪x.1,p t⟫ * I) *
      Complex.exp (↑⟪x.2,q t⟫ * I)) (fun y : V => Complex.exp (↑⟪y,g t⟫ * I)),
      integral_prod_mul (fun x : ℂ => Complex.exp (↑⟪x,p t⟫ * I))
        (fun x : ℂ => Complex.exp (↑⟪x,q t⟫ * I))]
  rw [← charFun_apply, ← charFun_apply, ← charFun_apply, gaussCF, gaussCF, gaussCF,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hh := congrArg Complex.ofReal (hn t)
  simp only [ofReal_add, ofReal_pow] at hh
  rw [hh]
  ring

#print axioms planeGaussian
#print axioms joinLaw
end
end TypicalBH.Radial

