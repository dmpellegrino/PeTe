import ExceptionalTime
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

namespace ClockData
variable (a : ClockData n p)


def major (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :=
  4*a.remainderEnergy hp G i t + 12*a.kernelEnergy i t + 16*a.exceptionalMass i t

def threeCosts (hp : 1 < p) (G : DiskHilbert (n+1) p) :=
  ∑ i, (4*(∫ t in Ici a.start, a.remainderEnergy hp G i t) +
    12*(∫ t in Ici a.start, a.kernelEnergy i t) + 80*(∫ z, a.badCost i z ∂bergman p))

theorem major_integral (hp : 1 < p) (G : DiskHilbert (n+1) p) (hw : ∀ i, ‖a.w i‖ < 1)
    (i : Fin (n+1)) (hr : IntegrableOn (a.remainderEnergy hp G i) (Ici a.start))
    (hk : IntegrableOn (a.kernelEnergy i) (Ici a.start))
    (hb : Integrable (a.badCost i) (bergman p)) :
    IntegrableOn (a.major hp G i) (Ici a.start) ∧
    (∫ t in Ici a.start, a.major hp G i t) ≤
      4*(∫ t in Ici a.start, a.remainderEnergy hp G i t) +
      12*(∫ t in Ici a.start, a.kernelEnergy i t) + 80*(∫ z, a.badCost i z ∂bergman p) := by
  obtain ⟨he,ha⟩ := a.exceptional_bound hp hw i hb
  unfold IntegrableOn at hr hk he
  have hl := (hr.const_mul 4).add (hk.const_mul 12)
  change Integrable (fun t => 4*a.remainderEnergy hp G i t + 12*a.kernelEnergy i t) (volume.restrict (Ici a.start)) at hl
  refine ⟨hl.add (he.const_mul 16),?_⟩
  unfold major
  rw [integral_add hl (he.const_mul 16),integral_add (hr.const_mul 4) (hk.const_mul 12),
    integral_const_mul,integral_const_mul,integral_const_mul]
  linarith
theorem three_budget (hp : 1 < p) (G : DiskHilbert (n+1) p) {d : ℝ} (hd : 0 < d)
    (hm : IntegrableOn (a.rejectedMass G) (Ici a.start))
    (hw : ∀ i, Integrable (a.window hp G i) (bergmanLaw (n+1) p))
    (hc : ∀ i, ‖a.w i‖ < 1)
    (hr : ∀ i, IntegrableOn (a.remainderEnergy hp G i) (Ici a.start))
    (hk : ∀ i, IntegrableOn (a.kernelEnergy i) (Ici a.start))
    (hb : ∀ i, Integrable (a.badCost i) (bergman p)) :
    (∫ t in Ici a.start, energyTime p G t) ≤
      (1+d)*((∫ t in Ici a.start, a.rejectedMass G t) + 2*a.weightedLoss hp G) +
      (1+d⁻¹)*a.threeCosts hp G := by
  let ν := (volume : Measure ℝ).restrict (Ici a.start)
  have hl (i : Fin (n+1)) (_ : i ∈ Finset.univ) : Integrable (a.loss hp G i) ν :=
    (a.loss_integral hp G i (hw i)).1
  have he (i : Fin (n+1)) (_ : i ∈ Finset.univ) : Integrable (a.major hp G i) ν :=
    (a.major_integral hp G hc i (hr i) (hk i) (hb i)).1
  have il := (integrable_finset_sum _ hl).const_mul (2:ℝ)
  have im : Integrable (a.rejectedMass G) ν := hm
  have ia := (im.add il).const_mul (1+d)
  have ib := (integrable_finset_sum _ he).const_mul (1+d⁻¹)
  have h0 : ∀ t, 0 ≤ energyTime p G t := fun t =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (ia.add ib)
    (Filter.Eventually.of_forall fun t => (a.timed_tail hp G hd t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        a.projected_energy hp G i t) (by positivity))))).trans ?_
  simp only [Pi.add_apply] at ia ⊢
  rw [integral_add ia ib,integral_const_mul,integral_const_mul,integral_add im il,
    integral_const_mul,integral_finset_sum _ hl,integral_finset_sum _ he]
  have eq (i) : (∫ t, a.loss hp G i t ∂ν) = ∫ y, a.window hp G i y ∂bergmanLaw (n+1) p :=
    (a.loss_integral hp G i (hw i)).2
  simp_rw [eq]
  unfold threeCosts
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => (a.major_integral hp G hc i (hr i) (hk i) (hb i)).2)
    (by positivity))
end ClockData

theorem polynomial_three_costs (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let q := polynomialDensity κ P
    let G := polyVector hp (hp.trans_le hpk) P
    let d := (p-1)/10
    ∃ (w : Fin (n+1) → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      ∀ H : ℝ, 0 ≤ H → ∀ (B : Fin (n+1) → OneDisk p)
        (u : Fin (n+1) → DiskHilbert n p) (hv : ∀ i, ‖u i‖ ≤ 1),
      let a := polyClock hp (hp.trans_le hpk) P w R H B u hv
      (∀ i, Integrable (a.window hp G i) (bergmanLaw (n+1) p)) →
      (∀ i, IntegrableOn (a.remainderEnergy hp G i) (Ici a.start)) →
      (∀ i, IntegrableOn (a.kernelEnergy i) (Ici a.start)) →
      (∀ i, Integrable (a.badCost i) (bergman p)) →
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*a.weightedLoss hp G + (1+d⁻¹)*a.threeCosts hp G) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,_,_,ht⟩ := integrated_rejection hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a hi hj hk hx
  have h := ht H hH
  let mass := a.rejectedMass G
  have hm : IntegrableOn mass (Ici a.start) := by
    unfold mass G
    simp_rw [funext (clock_mass hp (hp.trans_le hpk) P a)]
    exact h.1
  have hb := a.three_budget hp G (show 0 < d from div_pos (sub_pos.mpr hp) (by norm_num)) hm hi hw hj hk hx
  unfold G at hb
  rw [vector_energy,funext (clock_mass hp (hp.trans_le hpk) P a)] at hb
  have hs := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/κ by
    have := hp.trans_le hpk
    exact div_nonneg (by norm_num) (by linarith))
  dsimp only [a,polyClock,ClockData.start,d,G,g,q,L] at hs ⊢
  have h1 := h.2.1
  have h2 := h.2.2
  linarith only [hs,h1,h2]

#print axioms polynomial_three_costs
end Helson
