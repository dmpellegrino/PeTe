import IndicatorPair
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem tensor_mem (e : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => e z.1 * u z.2) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun z : X × Y => e z.1 * u z.2) (μ.prod ν) :=
    ((Lp.memLp e).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.memLp u).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp_rw [norm_mul,mul_pow]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp e).aestronglyMeasurable).mp
    (Lp.memLp e)).mul_prod
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u))

def tensorVec (e : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) := (tensor_mem e u).toLp _

theorem tensor_ae (e : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    ⇑(tensorVec e u) =ᵐ[μ.prod ν] fun z => e z.1 * u z.2 :=
  (tensor_mem e u).coeFn_toLp

theorem lp_sq_integral (e : Lp ℂ 2 μ) : ‖e‖^2 = ∫ x, ‖e x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem tensor_sq (e : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    ‖tensorVec e u‖^2 = ‖e‖^2 * ‖u‖^2 := by
  rw [lp_sq_integral,lp_sq_integral e,lp_sq_integral u,
    ← integral_prod_mul (fun x => ‖e x‖^2) (fun y => ‖u y‖^2)]
  apply integral_congr_ae
  filter_upwards [tensor_ae e u] with z h
  rw [h,norm_mul,mul_pow]

def tensorLinear (e : Lp ℂ 2 μ) : Lp ℂ 2 ν →ₗ[ℝ] Lp ℂ 2 (μ.prod ν) where
  toFun := tensorVec e
  map_add' u v := by
    apply Lp.ext
    have ha : ∀ᵐ z ∂μ.prod ν, (u+v : Lp ℂ 2 ν) z.2 = u z.2 + v z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u v)
    filter_upwards [tensor_ae e (u+v),Lp.coeFn_add (tensorVec e u) (tensorVec e v),
      tensor_ae e u,tensor_ae e v,ha] with z h i j k l
    rw [h,i,Pi.add_apply,j,k,l,mul_add]
  map_smul' r u := by
    change tensorVec e (r • u) = r • tensorVec e u
    apply Lp.ext
    have ha : ∀ᵐ z ∂μ.prod ν, (r • u : Lp ℂ 2 ν) z.2 = r • u z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul r u)
    filter_upwards [tensor_ae e (r • u),Lp.coeFn_smul r (tensorVec e u),
      tensor_ae e u,ha] with z h i j k
    rw [h,i,Pi.smul_apply,j,k,mul_smul_comm]

def tensorSlice (e : Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 (μ.prod ν) :=
  (tensorLinear e).mkContinuous ‖e‖ (by
    intro u
    change ‖tensorVec e u‖ ≤ ‖e‖ * ‖u‖
    exact le_of_sq_le_sq (by rw [tensor_sq,mul_pow]) (by positivity))

#print axioms tensorSlice
end Helson
