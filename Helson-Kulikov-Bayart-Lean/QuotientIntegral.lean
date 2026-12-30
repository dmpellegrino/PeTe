import Helson

noncomputable section
namespace Helson
open MeasureTheory Set

theorem quotient_integral {x y h : ℝ} (hxy : x < y) (hh : 0 < h) (hs : h ≤ y-x)
    (F : ℝ → ℝ) (hm : MonotoneOn F (Icc x y)) :
    IntegrableOn (fun t => (F (min (t+h) y)-F t)/h) (Ioc x y) volume ∧
    (∫ t in Ioc x y, (F (min (t+h) y)-F t)/h) ≤ F y-F x := by
  let G := fun t => F (min t y)
  have hg : MonotoneOn G (Ici x) := by
    intro u hu v hv huv
    exact hm ⟨le_min hu hxy.le, min_le_right _ _⟩ ⟨le_min hv hxy.le, min_le_right _ _⟩
      (min_le_min_right y huv)
  have ig {u v : ℝ} (hu : x ≤ u) (huv : u ≤ v) : IntervalIntegrable G volume u v := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hg.mono fun t ht => hu.trans ht.1
  have if' : IntervalIntegrable F volume x y := by
    apply MonotoneOn.intervalIntegrable
    rwa [uIcc_of_le hxy.le]
  have ih : IntervalIntegrable (fun t => G (t+h)) volume x y := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hxy.le]
    intro u hu v hv huv
    exact hg (hu.1.trans (le_add_of_nonneg_right hh.le))
      (hv.1.trans (le_add_of_nonneg_right hh.le)) (add_le_add_right huv h)
  refine ⟨((ih.1.sub if'.1).div_const h), ?_⟩
  have hxh : x ≤ x+h := le_add_of_nonneg_right hh.le
  have hxy' : x+h ≤ y := by linarith
  have hyh : y ≤ y+h := le_add_of_nonneg_right hh.le
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ig le_rfl hxh) (ig hxh hxy')
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ig hxh hxy') (ig hxy.le hyh)
  have h3 : (∫ t in x..y, G t) = ∫ t in x..y, F t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hxy.le]
    intro t ht
    exact congrArg F (min_eq_left ht.2)
  have h4 : (∫ _ in x..(x+h), F x) ≤ ∫ t in x..(x+h), G t := by
    apply intervalIntegral.integral_mono_on hxh intervalIntegrable_const (ig le_rfl hxh)
    intro t ht
    exact hm (left_mem_Icc.mpr hxy.le)
      ⟨le_min ht.1 hxy.le, min_le_right _ _⟩ (le_min ht.1 hxy.le)
  have h5 : (∫ t in y..(y+h), G t) = ∫ _ in y..(y+h), F y := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hyh]
    intro t ht
    exact congrArg F (min_eq_right ht.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h4 h5
  change (∫ t in Ioc x y, (G (t+h)-F t)/h) ≤ F y-F x
  rw [integral_div, div_le_iff₀ hh, ← intervalIntegral.integral_of_le hxy.le,
    intervalIntegral.integral_sub ih if', intervalIntegral.integral_comp_add_right G h]
  linarith only [h1,h2,h3,h4,h5]

#print axioms quotient_integral
end Helson
