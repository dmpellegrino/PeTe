import TensorSlice
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
variable {S T : Set X}

def firstCut (hs : MeasurableSet S) : Lp ℂ 2 (μ.prod ν) →L[ℝ] Lp ℂ 2 (μ.prod ν) :=
  cutMap (hs.preimage measurable_fst)

theorem cut_tensor (ht : MeasurableSet T) (B : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    firstCut ht (tensorSlice B u) = tensorSlice (cutMap ht B) u := by
  apply Lp.ext
  have ha : ∀ᵐ z ∂μ.prod ν, cutMap ht B z.1 = T.indicator (⇑B) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (cut_ae ht B)
  filter_upwards [cut_ae (ht.preimage measurable_fst) (tensorVec B u),tensor_ae B u,
    tensor_ae (cutMap ht B) u,ha] with z h i j k
  change cutVec (ht.preimage measurable_fst) (tensorVec B u) z = tensorVec (cutMap ht B) u z
  rw [h,j,k]
  by_cases hz : z.1 ∈ T
  · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' T from hz),Set.indicator_of_mem hz,i]
  · rw [Set.indicator_of_not_mem (show z ∉ Prod.fst ⁻¹' T from hz),Set.indicator_of_not_mem hz,zero_mul]

theorem cut_twice (ht : MeasurableSet T) (B : Lp ℂ 2 μ) :
    cutMap ht (cutMap ht B) = cutMap ht B := by
  apply Lp.ext
  filter_upwards [cut_ae ht (cutMap ht B),cut_ae ht B] with x h i
  change cutVec ht (cutMap ht B) x = cutVec ht B x
  rw [h]
  by_cases hx : x ∈ T
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_not_mem hx,i,Set.indicator_of_not_mem hx]

theorem product_pair (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) (B : Lp ℂ 2 μ) :
    CutPair (firstCut (ν := ν) hs) (firstCut ht) (tensorSlice (cutMap ht B)) := by
  apply indicator_pair _ _ (hd.preimage Prod.fst)
  intro u
  exact (cut_tensor ht (cutMap ht B) u).trans (by rw [cut_twice])

theorem product_regular {d : ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) (hd' : d = 0 ∨ d = 1) (B : Lp ℂ 2 μ)
    (u : Lp ℂ 2 ν) (hu : ‖u‖ ≤ 1) (G Z : Lp ℂ 2 (μ.prod ν))
    (hg : G = tensorSlice B u + Z) :
    let a := firstCut (μ := μ) (ν := ν) hs
    let c := firstCut (μ := μ) (ν := ν) ht
    let e := cutMap ht B
    let ρ := ‖c Z‖^2
    let A := tensorSlice (ν := ν) e
    let P := regOp a c A (‖e‖^2) ρ d
    let ξ := regularCoeff A (‖e‖^2) ρ (c G)
    (∀ H, ‖P H‖^2 ≤ ⟪H,P H⟫ ∧ ⟪H,P H⟫ ≤ ⟪H,(a+d • c) H⟫ ∧
      ⟪H,(a+d • c) H⟫ ≤ ‖H‖^2) ∧
    P G = a G + d • A ξ ∧
    0 ≤ ⟪G,(a+d • c) G - P G⟫ ∧ ⟪G,(a+d • c) G - P G⟫ ≤ 2*d*ρ ∧
    ‖ξ‖^2 ≤ 2 ∧ ‖(a+d • c) G - P G‖^2 ≤ 2*d*ρ := by
  intro a c e ρ A P ξ
  have hp : CutPair a c A := product_pair hs ht hd B
  have hn : ∀ v, ‖A v‖^2 = ‖e‖^2 * ‖v‖^2 := fun v => tensor_sq e v
  have he : c G - A u = c Z := by
    rw [hg,map_add,show c (tensorSlice B u) = A u from cut_tensor ht B u,add_sub_cancel_left]
  refine ⟨reg_bounds hp (sq_nonneg _) (sq_nonneg _) hn hd',?_⟩
  have h := reg_loss hp (sq_nonneg _) hn hd' G u hu
  rw [he] at h
  exact h

#print axioms product_regular
end Helson
