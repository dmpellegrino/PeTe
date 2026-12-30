import BergmanTail
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}

theorem mask_ae (hs : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ⇑(cutMap hs f) =ᵐ[μ] S.indicator (⇑f) := cut_ae hs f

theorem mask_comm (hs : MeasurableSet S) (ht : MeasurableSet T) :
    Commute (cutMap (μ := μ) hs) (cutMap ht) := by
  show cutMap hs * cutMap ht = cutMap ht * cutMap (μ := μ) hs
  apply ContinuousLinearMap.ext
  intro f
  change cutMap hs (cutMap ht f) = cutMap ht (cutMap hs f)
  apply Lp.ext
  filter_upwards [mask_ae hs (cutMap ht f),mask_ae ht (cutMap hs f),
    mask_ae hs f,mask_ae ht f] with x h i j k
  rw [h,i]
  by_cases a : x ∈ S <;> by_cases b : x ∈ T <;>
    simp only [Set.indicator,a,b,if_true,if_false,j,k,not_false_eq_true]

def accepted (U : ι → Set X) (l : List ι) := {x | ∀ i ∈ l, x ∈ U i}

theorem accepted_meas (U : ι → Set X) (hu : ∀ i, MeasurableSet (U i)) (l : List ι) :
    MeasurableSet (accepted U l) := by
  induction l with
  | nil => simp [accepted]
  | cons i l ih =>
    have e : accepted U (i::l) = U i ∩ accepted U l := by ext; simp [accepted]
    rw [e]
    exact (hu i).inter ih

theorem chain_mask (U : ι → Set X) (hu : ∀ i, MeasurableSet (U i)) (l : List ι)
    (f : Lp ℂ 2 μ) : ⇑(chain (fun i => cutMap (hu i)) l f) =ᵐ[μ]
      (accepted U l).indicator (⇑f) := by
  induction l with
  | nil =>
    change ⇑f =ᵐ[μ] _
    simp [accepted]
  | cons i l ih =>
    let g := chain (fun j => cutMap (hu j)) l f
    change ⇑(cutMap (hu i) g) =ᵐ[μ] _
    have e : accepted U (i::l) = U i ∩ accepted U l := by ext; simp [accepted]
    rw [e]
    filter_upwards [mask_ae (hu i) g,ih] with x h k
    change g x = _ at k
    rw [h]
    by_cases a : x ∈ U i <;> by_cases b : x ∈ accepted U l <;>
      simp [Set.indicator,a,b,k]

theorem rejected_mass (U : ι → Set X) (hu : ∀ i, MeasurableSet (U i)) (l : List ι)
    (f : Lp ℂ 2 μ) :
    ⟪f,f-chain (fun i => cutMap (hu i)) l f⟫ = ∫ x in (accepted U l)ᶜ, ‖f x‖^2 ∂μ := by
  rw [L2.inner_def,← integral_indicator (accepted_meas U hu l).compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (chain (fun i => cutMap (hu i)) l f),chain_mask U hu l f]
    with x h k
  rw [h,Pi.sub_apply,k]
  by_cases a : x ∈ accepted U l <;> simp [Set.indicator,a,real_inner_self_eq_norm_sq]

#print axioms rejected_mass
end Helson
