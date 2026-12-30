import StripPerimeter
noncomputable section
namespace Helson
open Real Set MeasureTheory

theorem strip_rectangle {a b l u A : ℝ} (ha : 0 < a) (hab : a < b)
    (f g v : ℝ → ℝ → ℝ)
    (hg : ∀ y ∈ Ioo a b, Continuous (g y))
    (hv : ∀ y ∈ Ioo a b, Continuous (v y))
    (hf : ∀ y ∈ Ioo a b, ∀ x, HasDerivAt (f y) (g y x) x)
    (ends : ∀ y ∈ Ioo a b, f y l = 0 ∧ f y u = 0)
    (hit : ∀ y ∈ Ioo a b, ∃ t ∈ Icc l u, 1 ≤ f y t)
    (cm : ContinuousOn (fun y => ∫ x in l..u, f y x) (Icc a b))
    (cv : ContinuousOn (fun y => ∫ x in l..u, v y x) (Icc a b))
    (dm : ∀ y ∈ Icc a b, HasDerivAt (fun s => ∫ x in l..u, f s x) (∫ x in l..u, v y x) y)
    (ip : IntervalIntegrable (fun y => (∫ x in l..u, √(g y x^2+v y x^2))/y) volume a b)
    (hA : 0 ≤ A) (hm : (∫ y in a..b, (∫ x in l..u, f y x)/y^2) = 4*π*A) :
    2*√π*isoTarget A ≤ (∫ y in a..b, (∫ x in l..u, √(g y x^2+v y x^2))/y) +
      (∫ x in l..u, f a x)/a + (∫ x in l..u, f b x)/b := by
  apply strip_perimeter (P := fun y => ∫ x in l..u, √(g y x^2+v y x^2))
    ha hab cm cv dm ip hA hm
  intro y hy z hl hu
  obtain ⟨t,ht,h₁⟩ := hit y hy
  have e : stripSlope 1 = 1 := by norm_num [stripSlope]
  have h := strip_slice (hg y hy) (hv y hy) (hf y hy) ht (ends y hy).1 (ends y hy).2 h₁
    (r := 1) (d := 1) (y := 1-z) one_pos (by rw [e]; constructor <;> linarith)
  rw [e,one_mul,sub_sub_cancel] at h
  exact h

#print axioms strip_rectangle
end Helson
