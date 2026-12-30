import TwoEnergies
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem omit_preserving (hp : 1 < p) (i : Fin (n+1)) :
    MeasurePreserving (fun y => y ∘ i.succAbove) (bergmanLaw (n+1) p) (bergmanLaw n p) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h : MeasurePreserving Prod.snd ((bergman p).prod (bergmanLaw n p)) (bergmanLaw n p) :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact h.comp (extract_preserving hp i)

def sliceAtZero (p κ : ℝ) (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1))
    (w : ℂ) (y : Fin n → ℂ) :=
  mazur κ (analyticSlice p κ P i w 0 ((extractCoord i).symm (0,y)))

theorem slice_zero_eval (p κ : ℝ) (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1))
    (w : ℂ) (y : Fin (n+1) → ℂ) :
    sliceAtZero p κ P i w (y ∘ i.succAbove) = mazur κ (analyticSlice p κ P i w 0 y) := by
  unfold sliceAtZero analyticSlice
  have e : (extractCoord i).symm (0,y ∘ i.succAbove) = Function.update y i 0 :=
    Fin.insertNth_removeNth i 0 y
  rw [e,Function.update_idem]

theorem slice_zero_meas (p κ : ℝ) (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1))
    (w : ℂ) : Measurable (sliceAtZero p κ P i w) := by
  have h : Measurable (fun y : Fin n → ℂ => (extractCoord i).symm (0,y)) :=
    (extractCoord i).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have he := P.continuous_eval.measurable.comp
    ((measurable_update' (a := i)).comp (h.prodMk (measurable_const (a := phi w 0))))
  unfold sliceAtZero analyticSlice mazur mazurFactor
  fun_prop

theorem slice_zero_mem (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (w : ℂ) : MemLp (sliceAtZero p κ P i w) 2 (bergmanLaw n p) := by
  have m := slice_zero_meas p κ P i w
  apply (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
  apply ((omit_preserving hp i).integrable_comp (m.norm.pow_const 2).aestronglyMeasurable).mp
  change Integrable (fun y : Fin (n+1) → ℂ => ‖sliceAtZero p κ P i w (y ∘ i.succAbove)‖^2) (bergmanLaw (n+1) p)
  simp_rw [slice_zero_eval,mazur_norm_sq hk]
  apply joint_cont_integrable hp
  have c : Continuous (fun y : Fin (n+1) → ℂ => analyticSlice p κ P i w 0 y) := by
    unfold analyticSlice
    exact continuous_const.mul (P.continuous_eval.comp (by fun_prop))
  exact c.norm.rpow_const fun _ => Or.inr (by linarith)

def centerVector (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (w : ℂ) : DiskHilbert n p :=
  (slice_zero_mem hp hk P i w).toLp _

theorem centerVector_ae (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (w : ℂ) :
    ∀ᵐ y ∂bergmanLaw (n+1) p, centerVector hp hk P i w (y ∘ i.succAbove) =
      mazur κ (analyticSlice p κ P i w 0 y) := by
  filter_upwards [(omit_preserving hp i).quasiMeasurePreserving.ae
    (slice_zero_mem hp hk P i w).coeFn_toLp] with y hy
  exact hy.trans (slice_zero_eval p κ P i w y)

theorem centerVector_sq (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (i : Fin (n+1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖centerVector hp hk P i w‖^2 = recentered p (polynomialMarginal p κ P i) w 0 := by
  letI := bergman_law_probability n hp
  let v := centerVector hp hk P i w
  have m := omit_preserving hp i
  have e := integral_map m.measurable.aemeasurable
    (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).aestronglyMeasurable
      (μ := Measure.map (fun y => y ∘ i.succAbove) (bergmanLaw (n+1) p)))
  rw [m.map_eq] at e
  rw [lp_sq_integral,e,← square_slice p κ P i hw 0]
  apply integral_congr_ae
  filter_upwards [centerVector_ae hp hk P i w] with y hy
  change ‖centerVector hp hk P i w (y ∘ i.succAbove)‖^2 = _
  rw [hy,mazur_norm_sq hk,analyticSlice_power hp hk P i hw 0 (by simp)]
  rfl

theorem centerVector_small (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    (i : Fin (n+1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖centerVector hp hk P i w‖ ≤ 1 := by
  have h : ‖centerVector hp hk P i w‖^2 ≤ 1 := by
    rw [centerVector_sq hp hk P i hw,recentered_zero]
    exact (marginal_center_bounds hp hk P hn i hw).1
  nlinarith

#print axioms centerVector_small
end Helson
