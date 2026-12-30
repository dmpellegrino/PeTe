import CayleyCoords
import CayleyWeights
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

variable {g : ℂ → ℝ} {c d l u : ℝ}

theorem cay_mass (cg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    (hc : 0 < c) (hb : cayBox g c d l u) {t : ℝ} (ht : 0 < t) :
    halfMass (halfLevel (stripBox c d l u) (xyF (cayPull g)) t) = closedTail g t := by
  let F := fun z => if t ≤ g z then tauWeight z else 0
  have hf : ∀ z ∉ tsupport g, F z = 0 := by
    intro z hz
    exact if_neg fun h => hz (subset_tsupport g (ht.trans_le h).ne')
  have hm : MeasurableSet ((xyF (cayPull g)).uncurry ⁻¹' Ici t) :=
    (xy_cont (cay_regular cg hs)).measurable measurableSet_Ici
  unfold closedTail halfMass halfLevel
  rw [cay_area hs hc hb F hf,← setIntegral_indicator hm,← integral_div]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  dsimp only
  have hz : 0 < (xy p).re := hc.trans_le hp.1.1
  have eq : (xyF (cayPull g)).uncurry p = g (cay (xy p)) := if_neg (cay_ne hz)
  by_cases h : t ≤ g (cay (xy p))
  · rw [indicator_of_mem (show p ∈ (xyF (cayPull g)).uncurry ⁻¹' Ici t from
      show t ≤ (xyF (cayPull g)).uncurry p by rwa [eq])]
    dsimp only [F]
    rw [if_pos h,cay_weight hz]
    rfl
  rw [indicator_of_not_mem (show p ∉ (xyF (cayPull g)).uncurry ⁻¹' Ici t from
    show ¬ t ≤ (xyF (cayPull g)).uncurry p by rwa [eq])]
  simp [F,h]

theorem cay_variation (cg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    (hc : 0 < c) (hb : cayBox g c d l u) :
    stripVariation (stripBox c d l u) (xyF (cayPull g)) (xyD (cayPull g) Complex.I)
      (xyD (cayPull g) 1) = fun t => 2*√π * diskVariation g t := by
  funext t
  let F := fun z => if g z ≤ t then √(planeEnergy g z)*√(tauWeight z) else 0
  have hf : ∀ z ∉ tsupport g, F z = 0 := by
    intro z hz
    simp [F,planeEnergy,fderiv_of_not_mem_tsupport ℝ hz]
  unfold stripVariation diskVariation
  rw [cay_area hs hc hb F hf,← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  dsimp only
  have hz : 0 < (xy p).re := hc.trans_le hp.1.1
  have eq : (xyF (cayPull g)).uncurry p = g (cay (xy p)) := if_neg (cay_ne hz)
  by_cases h : g (cay (xy p)) ≤ t
  · rw [indicator_of_mem (show p ∈ (xyF (cayPull g)).uncurry ⁻¹' Iic t from
      show (xyF (cayPull g)).uncurry p ≤ t by rwa [eq])]
    dsimp only [F]
    rw [if_pos h,← cay_density cg hz]
    unfold stripDensity
    rw [add_comm]
    rfl
  rw [indicator_of_not_mem (show p ∉ (xyF (cayPull g)).uncurry ⁻¹' Iic t from
    show ¬ (xyF (cayPull g)).uncurry p ≤ t by rwa [eq])]
  simp [F,h]

#print axioms cay_mass
#print axioms cay_variation
end Helson
