import FluxLocal
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

theorem isoTarget_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    isoTarget (a+b) ≤ isoTarget a + isoTarget b := by
  unfold isoTarget
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have he (x : ℝ) (hx : 0 ≤ x) : x ≤ Real.sqrt (x*(1+x)) := by
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [Real.sq_sqrt (show 0 ≤ a*(1+a) by positivity),
    Real.sq_sqrt (show 0 ≤ b*(1+b) by positivity),
    mul_le_mul (he a ha) (he b hb) hb (Real.sqrt_nonneg _)]

theorem mix_norm {x y u v t w : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : x^2+y^2 ≤ w) (k : u^2+v^2 ≤ w) :
    (t*x+(1-t)*u)^2+(t*y+(1-t)*v)^2 ≤ w := by
  have he := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (add_nonneg (sq_nonneg (x-u)) (sq_nonneg (y-v)))
  linarith only [he, mul_le_mul_of_nonneg_left h ht.1,
    mul_le_mul_of_nonneg_left k (sub_nonneg.mpr ht.2)]

theorem flux_union {K L : Set ℂ} (hk : IsCompact K) (hl : IsCompact L)
    (sk : K ⊆ Metric.ball (0:ℂ) 1) (sl : L ⊆ Metric.ball (0:ℂ) 1)
    (hd : Disjoint K L) (fk : FluxAt K) (fl : FluxAt L) : FluxAt (K ∪ L) := by
  have ha : hypMass (K ∪ L) = hypMass K + hypMass L := by
    unfold hypMass
    rw [indicator_union_of_disjoint hd, integral_add (hypMass_int hk sk) (hypMass_int hl sl)]
  intro c hc
  rw [ha] at hc
  have he := hc.trans_le (isoTarget_subadd (hypMass_pos K) (hypMass_pos L))
  obtain ⟨b,hb,hb'⟩ := exists_between (show c-isoTarget (hypMass L) < isoTarget (hypMass K) by linarith)
  obtain ⟨X,Y,cx,cy,hxy,hk'⟩ := fk b hb'
  obtain ⟨U,V,cu,cv,huv,hl'⟩ := fl (c-b) (by linarith)
  obtain ⟨θ,ct,bt,et,st⟩ := flux_cutoff hk hl.isClosed.isOpen_compl hd.subset_compl_right
  let m := fun (f g : ℂ → ℝ) (z : ℂ) => θ z*f z + (1-θ z)*g z
  have cm {f g : ℂ → ℝ} (cf : ContDiff ℝ 1 f) (cg : ContDiff ℝ 1 g) :
      ContDiff ℝ 1 (m f g) := (ct.mul cf).add ((contDiff_const.sub ct).mul cg)
  refine ⟨_,_,cm cx cu,cm cy cv,fun z hz => mix_norm (bt z) (hxy z hz) (huv z hz),?_⟩
  have eq : (K ∪ L).indicator (planeDiv (m X U) (m Y V)) =
      K.indicator (planeDiv X Y) + L.indicator (planeDiv U V) := by
    ext z
    by_cases h : z ∈ K
    · have e (f g) : m f g =ᶠ[𝓝 z] f := by
        filter_upwards [et z h] with w hw
        simp [m,hw]
      simp [h,disjoint_left.mp hd h,div_local (e X U) (e Y V)]
    by_cases l : z ∈ L
    · have e (f g) : m f g =ᶠ[𝓝 z] g := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport θ from
          fun hz => st hz l)] with w hw
        simp [m,hw]
      simp [h,l,div_local (e X U) (e Y V)]
    simp [h,l]
  rw [eq]
  simp only [Pi.add_apply]
  rw [integral_add ((div_integrable cx cy).indicator hk.measurableSet)
    ((div_integrable cu cv).indicator hl.measurableSet)]
  linarith only [hk',hl']

#print axioms isoTarget_subadd
#print axioms mix_norm
#print axioms flux_union
end Helson
