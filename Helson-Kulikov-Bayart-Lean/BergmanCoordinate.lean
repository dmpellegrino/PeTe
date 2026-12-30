import ProductCut
import CutEnergy
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {p : ℝ} {S T : Set ℂ}

def extractCoord (j : Fin (n+1)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℂ) j

theorem extract_preserving (hp : 1 < p) (j : Fin (n+1)) :
    MeasurePreserving (extractCoord j) (bergmanLaw (n+1) p)
      ((bergman p).prod (bergmanLaw n p)) := by
  letI := bergman_probability hp
  exact measurePreserving_piFinSuccAbove (fun _ => bergman p) j

def reassemble (hp : 1 < p) (j : Fin (n+1)) :
    Lp ℂ 2 ((bergman p).prod (bergmanLaw n p)) →ₗᵢ[ℝ] Lp ℂ 2 (bergmanLaw (n+1) p) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (extract_preserving hp j)

def coordSlice (hp : 1 < p) (j : Fin (n+1)) (B : Lp ℂ 2 (bergman p)) :
    Lp ℂ 2 (bergmanLaw n p) →L[ℝ] Lp ℂ 2 (bergmanLaw (n+1) p) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  exact (reassemble hp j).toContinuousLinearMap.comp (tensorSlice B)

def coordCut (j : Fin (n+1)) (hs : MeasurableSet S) :
    Lp ℂ 2 (bergmanLaw (n+1) p) →L[ℝ] Lp ℂ 2 (bergmanLaw (n+1) p) :=
  cutMap (hs.preimage (measurable_pi_apply j))

theorem coord_sq (hp : 1 < p) (j : Fin (n+1)) (B : Lp ℂ 2 (bergman p))
    (u : Lp ℂ 2 (bergmanLaw n p)) :
    ‖coordSlice hp j B u‖^2 = ‖B‖^2 * ‖u‖^2 := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  change ‖reassemble hp j (tensorVec B u)‖^2 = _
  rw [LinearIsometry.norm_map,tensor_sq]

theorem coord_ae (hp : 1 < p) (j : Fin (n+1)) (B : Lp ℂ 2 (bergman p))
    (u : Lp ℂ 2 (bergmanLaw n p)) :
    ⇑(coordSlice hp j B u) =ᵐ[bergmanLaw (n+1) p] fun y => B (y j) * u (y ∘ j.succAbove) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h := extract_preserving hp j
  exact (Lp.coeFn_compMeasurePreserving (tensorVec B u) h).trans
    (h.quasiMeasurePreserving.ae (tensor_ae B u))

theorem coord_restrict (hp : 1 < p) (j : Fin (n+1)) (ht : MeasurableSet T)
    (B : Lp ℂ 2 (bergman p)) (u : Lp ℂ 2 (bergmanLaw n p)) :
    coordCut j ht (coordSlice hp j B u) = coordSlice hp j (cutMap ht B) u := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have ha : ∀ᵐ z ∂(bergman p).prod (bergmanLaw n p), cutMap ht B z.1 = T.indicator (⇑B) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (cut_ae ht B)
  have hb : ∀ᵐ y ∂bergmanLaw (n+1) p, cutMap ht B (y j) = T.indicator (⇑B) (y j) :=
    (extract_preserving hp j).quasiMeasurePreserving.ae ha
  apply Lp.ext
  unfold coordCut
  filter_upwards [cut_ae (ht.preimage (measurable_pi_apply j)) (coordSlice hp j B u),
    coord_ae hp j B u,coord_ae hp j (cutMap ht B) u,hb] with y h i k l
  exact h.trans (by
    rw [k,l]
    by_cases hy : y j ∈ T
    · rw [Set.indicator_of_mem (show y ∈ (fun w : Fin (n+1) → ℂ => w j) ⁻¹' T from hy),
        Set.indicator_of_mem hy,i]
    · rw [Set.indicator_of_not_mem (show y ∉ (fun w : Fin (n+1) → ℂ => w j) ⁻¹' T from hy),
        Set.indicator_of_not_mem hy,zero_mul])

theorem coordinate_regular (hp₀ : 1 < p) (j : Fin (n+1)) {d : ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) (hd' : d = 0 ∨ d = 1) (B : Lp ℂ 2 (bergman p))
    (u : Lp ℂ 2 (bergmanLaw n p)) (hu : ‖u‖ ≤ 1) (G Z : Lp ℂ 2 (bergmanLaw (n+1) p))
    (hg : G = coordSlice hp₀ j B u + Z) :
    let a := coordCut (p := p) j hs
    let c := coordCut (p := p) j ht
    let e := cutMap ht B
    let ρ := ‖c Z‖^2
    let A := coordSlice hp₀ j e
    let P := regOp a c A (‖e‖^2) ρ d
    let ξ := regularCoeff A (‖e‖^2) ρ (c G)
    (∀ H, ‖P H‖^2 ≤ ⟪H,P H⟫ ∧ ⟪H,P H⟫ ≤ ⟪H,(a+d • c) H⟫ ∧
      ⟪H,(a+d • c) H⟫ ≤ ‖H‖^2) ∧
    P G = a G + d • A ξ ∧
    0 ≤ ⟪G,(a+d • c) G - P G⟫ ∧ ⟪G,(a+d • c) G - P G⟫ ≤ 2*d*ρ ∧
    ‖ξ‖^2 ≤ 2 ∧ ‖(a+d • c) G - P G‖^2 ≤ 2*d*ρ := by
  intro a c e ρ A P ξ
  have hp : CutPair a c A := by
    letI := bergman_probability hp₀
    apply indicator_pair _ _ (hd.preimage (fun y : Fin (n+1) → ℂ => y j))
    intro v
    exact (coord_restrict hp₀ j ht (cutMap ht B) v).trans (by rw [cut_twice])
  have hn : ∀ v, ‖A v‖^2 = ‖e‖^2 * ‖v‖^2 := fun v => coord_sq hp₀ j e v
  have he : c G - A u = c Z := by
    rw [hg,map_add,show c (coordSlice hp₀ j B u) = A u from coord_restrict hp₀ j ht B u,add_sub_cancel_left]
  refine ⟨reg_bounds hp (sq_nonneg _) (sq_nonneg _) hn hd',?_⟩
  have h := reg_loss hp (sq_nonneg _) hn hd' G u hu
  rw [he] at h
  exact h

#print axioms coordinate_regular
end Helson
