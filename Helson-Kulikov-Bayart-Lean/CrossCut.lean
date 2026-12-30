import MaskMass
noncomputable section
namespace Helson
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

theorem commute_regular {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {a c D : H →L[ℝ] H} {R : E →L[ℝ] E} {A : E →L[ℝ] H}
    (sd : ∀ x y, ⟪D x,y⟫ = ⟪x,D y⟫) (sr : ∀ x y, ⟪R x,y⟫ = ⟪x,R y⟫)
    (ha : Commute D a) (hc : Commute D c) (ht : ∀ y, D (A y) = A (R y))
    (b ρ d : ℝ) : Commute D (regOp a c A b ρ d) := by
  have ad (x) : R (A.adjoint x) = A.adjoint (D x) := by
    apply ext_inner_right ℝ
    intro y
    rw [sr,adjoint_inner_left,adjoint_inner_left,sd,ht]
  show D * regOp a c A b ρ d = regOp a c A b ρ d * D
  apply ContinuousLinearMap.ext
  intro x
  have ea : D (a x) = a (D x) := DFunLike.congr_fun ha.eq x
  have ec : D (c x) = c (D x) := DFunLike.congr_fun hc.eq x
  change D (a x + d • A ((b+ρ)⁻¹ • A.adjoint (c x))) =
    a (D x) + d • A ((b+ρ)⁻¹ • A.adjoint (c (D x)))
  rw [map_add,map_smul,ea,ht,map_smul,ad,ec]

variable {n : ℕ} {p : ℝ} {S T U : Set ℂ}

theorem other_cut (hp : 1 < p) (j : Fin (n+1)) (k : Fin n)
    (hu : MeasurableSet U) (e : Lp ℂ 2 (bergman p)) (v : DiskHilbert n p) :
    coordCut (j.succAbove k) hu (coordSlice hp j e v) =
      coordSlice hp j e (cutMap (hu.preimage (measurable_pi_apply k)) v) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h : ∀ᵐ z ∂(bergman p).prod (bergmanLaw n p),
      cutMap (hu.preimage (measurable_pi_apply k)) v z.2 = ((fun w => w k) ⁻¹' U).indicator (⇑v) z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (mask_ae (hu.preimage (measurable_pi_apply k)) v)
  have hh : ∀ᵐ y ∂bergmanLaw (n+1) p,
      cutMap (hu.preimage (measurable_pi_apply k)) v (y ∘ j.succAbove) =
      ((fun w => w k) ⁻¹' U).indicator (⇑v) (y ∘ j.succAbove) :=
    (extract_preserving hp j).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [mask_ae (hu.preimage (measurable_pi_apply (j.succAbove k)))
    (coordSlice hp j e v),coord_ae hp j e v,coord_ae hp j e (cutMap (hu.preimage (measurable_pi_apply k)) v),hh]
    with y a b c f
  exact a.trans (by
    rw [c,f]
    by_cases hy : y (j.succAbove k) ∈ U <;> simp [Set.indicator,hy,b])

theorem cross_cut (hp : 1 < p) {i j : Fin (n+1)} (hij : i ≠ j)
    (hu : MeasurableSet U) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (e : Lp ℂ 2 (bergman p)) (b ρ d : ℝ) :
    Commute (coordCut i hu) (regOp (coordCut j hs) (coordCut j ht) (coordSlice hp j e) b ρ d) := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
  exact commute_regular (cut_symmetric _) (cut_symmetric _) (mask_comm _ _) (mask_comm _ _)
    (other_cut hp j k hu e) b ρ d

#print axioms cross_cut
end Helson
