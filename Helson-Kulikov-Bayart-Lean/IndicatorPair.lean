import RegularOperator
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cutVec (hs : MeasurableSet S) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp f).indicator hs).toLp _

theorem cut_ae (hs : MeasurableSet S) (f : Lp ℂ 2 μ) :
    ⇑(cutVec hs f) =ᵐ[μ] S.indicator (⇑f) :=
  ((Lp.memLp f).indicator hs).coeFn_toLp

def cutLinear (hs : MeasurableSet S) : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ where
  toFun := cutVec hs
  map_add' f g := by
    apply Lp.ext
    filter_upwards [cut_ae hs (f+g),Lp.coeFn_add f g,Lp.coeFn_add (cutVec hs f) (cutVec hs g),
      cut_ae hs f,cut_ae hs g] with x h i j k l
    rw [h,j,Pi.add_apply,k,l]
    change (f+g : Lp ℂ 2 μ) x = f x + g x at i
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact i
    · simp [Set.indicator,hx]
  map_smul' r f := by
    change cutVec hs (r • f) = r • cutVec hs f
    apply Lp.ext
    filter_upwards [cut_ae hs (r • f),Lp.coeFn_smul r f,Lp.coeFn_smul r (cutVec hs f),
      cut_ae hs f] with x h i j k
    rw [h,j,Pi.smul_apply,k]
    by_cases hx : x ∈ S <;> simp [Set.indicator,hx,i]

def cutMap (hs : MeasurableSet S) : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (cutLinear hs).mkContinuous 1 (by
    intro f
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cut_ae hs f] with x h
    change ‖cutVec hs f x‖ ≤ ‖f x‖
    rw [h]
    by_cases hx : x ∈ S <;> simp [Set.indicator,hx])

theorem cut_inner (hs : MeasurableSet S) (f g : Lp ℂ 2 μ) :
    ⟪f,cutMap hs g⟫ = ⟪cutMap hs f,cutMap hs g⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae hs f,cut_ae hs g] with x h i
  change ⟪f x,cutVec hs g x⟫ = ⟪cutVec hs f x,cutVec hs g x⟫
  rw [h,i]
  by_cases hx : x ∈ S <;> simp [Set.indicator,hx]

theorem disjoint_inner (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) (f g : Lp ℂ 2 μ) :
    ⟪cutMap hs f,cutMap ht g⟫ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [cut_ae hs f,cut_ae ht g] with x h i
  change ⟪cutVec hs f x,cutVec ht g x⟫ = 0
  rw [h,i]
  by_cases hx : x ∈ S
  · simp [Set.indicator,Set.disjoint_left.mp hd hx]
  · simp [Set.indicator,hx]

theorem indicator_pair (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hd : Disjoint S T) (A : E →L[ℝ] Lp ℂ 2 μ) (ha : ∀ x, cutMap ht (A x) = A x) :
    CutPair (cutMap hs) (cutMap ht) A where
  left f := (cut_inner hs f f).trans (real_inner_self_eq_norm_sq _)
  right f := (cut_inner ht f f).trans (real_inner_self_eq_norm_sq _)
  disjoint f := disjoint_inner hs ht hd f f
  support := ha
  cross f x := by simpa only [ha] using disjoint_inner hs ht hd f (A x)
  restrict f x := by simpa only [ha] using cut_inner ht f (A x)

#print axioms indicator_pair
end Helson
