import NumeratorC
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section

theorem thresholdsC {y ε : ℝ} (hy : 0 < y) (hy1 : y < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 1 < (1-δ)/y ∧ 1 < (1+δ)/y ∧
      ((1+δ)/y)^2 < (1/y)^2+ε/4 ∧ (1/y)^2-ε/4 < ((1-δ)/y)^2 := by
  have h : 1 < 1/y := (lt_div_iff₀ hy).mpr (by linarith)
  have f : Tendsto (fun t : ℝ => (1+t)/y) (𝓝[>] 0) (𝓝 (1/y)) := by
    have h : ContinuousAt (fun t : ℝ => (1+t)/y) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have g : Tendsto (fun t : ℝ => (1-t)/y) (𝓝[>] 0) (𝓝 (1/y)) := by
    have h : ContinuousAt (fun t : ℝ => (1-t)/y) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hm,hp,hu,hl⟩ := (ht.and
    ((g.eventually (lt_mem_nhds h)).and ((f.eventually (lt_mem_nhds h)).and
      (((f.pow 2).eventually (gt_mem_nhds (show (1/y)^2 < (1/y)^2+ε/4 by linarith))).and
        ((g.pow 2).eventually (lt_mem_nhds (show (1/y)^2-ε/4 < (1/y)^2 by linarith))))))).exists
  exact ⟨δ,hδ,hm,hp,hu,hl⟩

theorem sandwichC {m n : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]
    {y δ H : ℝ} (hy : 0 < y) (hH : 0 < H) :
    let μ := gaussian (Coeff Λ)
    let s := √((Λ.card:ℝ)*H)
    let p := μ.real {a | numeratorC m a / denominatorC H a < y}
    let q := μ.real {a | δ < |numeratorC m a - 1|}
    μ.real {a | (1+δ)/y*s < supDisc Λ (coeffs a)} ≤ p + q ∧
    p ≤ μ.real {a | (1-δ)/y*s < supDisc Λ (coeffs a)} + q := by
  intro μ s p q
  have hn : 0 < (Λ.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have hs : 0 < s := by unfold s; positivity
  have pos (a : Coeff Λ) (ha : a ≠ 0) : 0 < denominatorC H a := by
    have ht := (parsevalDisc Λ (coeffs a)).2
    change √(energy (coeffs a)) ≤ _ at ht
    rw [coeff_energy, sqrt_sq (norm_nonneg _)] at ht
    exact div_pos ((norm_pos_iff.mpr ha).trans_le ht) hs
  constructor
  · refine le_trans ?_ (measureReal_union_le _ _)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [gaussian_nonzero (Λ := Λ)] with a ha
    intro hb
    by_cases hu : δ < |numeratorC m a-1|
    · exact Or.inr hu
    left
    have h : (1+δ)/y < denominatorC H a := (lt_div_iff₀ hs).mpr hb
    have hl := (div_lt_iff₀ hy).mp h
    exact (div_lt_iff₀ (pos a ha)).mpr (by linarith [(abs_le.mp (not_lt.mp hu)).2])
  · refine le_trans ?_ (measureReal_union_le _ _)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [gaussian_nonzero (Λ := Λ)] with a ha
    intro hb
    by_cases hu : δ < |numeratorC m a-1|
    · exact Or.inr hu
    left
    have h := (div_lt_iff₀ (pos a ha)).mp
      (show numeratorC m a / denominatorC H a < y from hb)
    have hl : (1-δ)/y < denominatorC H a :=
      (div_lt_iff₀ hy).mpr (by linarith [(abs_le.mp (not_lt.mp hu)).1])
    exact (lt_div_iff₀ hs).mp hl

#print axioms thresholdsC
#print axioms sandwichC
end
end TypicalBH
