import WeightedRemainder
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p s : ℝ}

def oneTurn (p t : ℝ) : OneDisk p →ₗᵢ[ℝ] OneDisk p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (turn_bergman p t)

def oneGap (B : OneDisk p) (t : ℝ) := ‖B-oneTurn p t B‖^2
def oneEnergy (s : ℝ) (B : OneDisk p) := (∫ t, oneGap B t ∂angleMeasure s)/2

theorem rotate_factor (hp : 1 < p) (j : Fin (n+1)) (B : OneDisk p)
    (v : DiskHilbert n p) (t : ℝ) :
    turnOp hp (axisTurn j t) (coordSlice hp j B v) =
      coordSlice hp j (oneTurn p t B) v := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h : ∀ᵐ z ∂(bergman p).prod (bergmanLaw n p),
      oneTurn p t B z.1 = B (turn t z.1) :=
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_compMeasurePreserving B (turn_bergman p t))
  have k : ∀ᵐ y ∂bergmanLaw (n+1) p, oneTurn p t B (y j) = B (turn t (y j)) :=
    (extract_preserving hp j).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [turn_ae hp (axisTurn j t) (coordSlice hp j B v),
    (spin_bergman hp (axisTurn j t)).quasiMeasurePreserving.ae (coord_ae hp j B v),
    coord_ae hp j (oneTurn p t B) v,k] with y a b c d
  refine a.trans (b.trans (Eq.trans ?_ c.symm))
  have e : spin (axisTurn j t) y j = turn t (y j) := by simp [axisTurn,spin,turn]
  have r : spin (axisTurn j t) y ∘ j.succAbove = y ∘ j.succAbove := by
    funext i
    simp [axisTurn,spin,Fin.succAbove_ne]
  rw [d,e,r]

theorem factor_gap (hp : 1 < p) (j : Fin (n+1)) (B : OneDisk p)
    (v : DiskHilbert n p) (t : ℝ) :
    ‖coordSlice hp j B v - turnOp hp (axisTurn j t) (coordSlice hp j B v)‖^2 =
      oneGap B t * ‖v‖^2 := by
  rw [rotate_factor]
  change ‖leftSlice hp j v B - leftSlice hp j v (oneTurn p t B)‖^2 = _
  rw [← map_sub]
  exact coord_sq hp j _ v

theorem factor_energy (hp : 1 < p) (hs : 0 < s) (j : Fin (n+1)) (B : OneDisk p)
    (v : DiskHilbert n p) :
    coordEnergy p s j (coordSlice hp j B v) = oneEnergy s B * ‖v‖^2 := by
  have h := (axis_integral hp hs (coordSlice hp j B v) j).2
  simp_rw [factor_gap] at h
  rw [integral_mul_const] at h
  unfold oneEnergy
  linarith

theorem gap_integrable (hp : 1 < p) (hs : 0 < s) (B : OneDisk p) :
    Integrable (oneGap B) (angleMeasure s) := by
  letI := bergman_law_probability 0 hp
  have h : MemLp (fun _ : Fin 0 → ℂ => (1:ℂ)) 2 (bergmanLaw 0 p) := memLp_const _
  let v := h.toLp _
  have e : ‖v‖^2 = 1 := by
    rw [lp_sq_integral]
    have he : (fun y => ‖v y‖^2) =ᵐ[bergmanLaw 0 p] fun _ => (1:ℝ) := by
      filter_upwards [h.coeFn_toLp] with y hy
      unfold v
      rw [hy,norm_one,one_pow]
    rw [integral_congr_ae he]
    simp
  have hi := (axis_integral hp hs (coordSlice hp (0 : Fin 1) B v) 0).1
  simp_rw [factor_gap,e,mul_one] at hi
  exact hi

theorem one_nonneg (s : ℝ) (B : OneDisk p) : 0 ≤ oneEnergy s B :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

theorem gap_cut {S : Set ℂ} (m : MeasurableSet S)
    (hr : ∀ t z, turn t z ∈ S ↔ z ∈ S) (B : OneDisk p) (t : ℝ) :
    oneGap (cutMap m B) t ≤ oneGap B t := by
  have e : oneTurn p t (cutMap m B) = cutMap m (oneTurn p t B) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (cutMap m B) (turn_bergman p t),
      (turn_bergman p t).quasiMeasurePreserving.ae (mask_ae m B),mask_ae m (oneTurn p t B),
      Lp.coeFn_compMeasurePreserving B (turn_bergman p t)] with z h i k l
    refine h.trans (i.trans (Eq.trans ?_ k.symm))
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem ((hr t z).mpr hz),Set.indicator_of_mem hz]
      exact l.symm
    · rw [Set.indicator_of_not_mem (mt (hr t z).mp hz),Set.indicator_of_not_mem hz]
  unfold oneGap
  rw [e,← map_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae m (B-oneTurn p t B)] with z hz
  rw [hz]
  by_cases h : z ∈ S <;> simp [Set.indicator,h]

theorem energy_cut (hp : 1 < p) (hs : 0 < s) {S : Set ℂ} (m : MeasurableSet S)
    (hr : ∀ t z, turn t z ∈ S ↔ z ∈ S) (B : OneDisk p) :
    oneEnergy s (cutMap m B) ≤ oneEnergy s B :=
  div_le_div_of_nonneg_right (integral_mono (gap_integrable hp hs _)
    (gap_integrable hp hs _) (gap_cut m hr B)) (by norm_num)

#print axioms factor_energy
#print axioms energy_cut
end Helson
