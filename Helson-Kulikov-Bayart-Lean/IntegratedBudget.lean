import ProjectionTime
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

namespace ClockData
variable (a : ClockData n p)

def weightedLoss (hp : 1 < p) (G : DiskHilbert (n+1) p) :=
  ∑ i, ∫ y, a.window hp G i y ∂bergmanLaw (n+1) p

def projectedTotal (hp : 1 < p) (G : DiskHilbert (n+1) p) :=
  ∑ i, ∫ t in Ici a.start, a.projected hp G i t

theorem budget (hp : 1 < p) (G : DiskHilbert (n+1) p) {d : ℝ} (hd : 0 < d)
    (hm : IntegrableOn (a.rejectedMass G) (Ici a.start))
    (hw : ∀ i, Integrable (a.window hp G i) (bergmanLaw (n+1) p))
    (hj : ∀ i, IntegrableOn (a.projected hp G i) (Ici a.start)) :
    (∫ t in Ici a.start, energyTime p G t) ≤
      (1+d)*((∫ t in Ici a.start, a.rejectedMass G t) + 2*a.weightedLoss hp G) +
      (1+d⁻¹)*a.projectedTotal hp G := by
  let ν := (volume : Measure ℝ).restrict (Ici a.start)
  have hl (i : Fin (n+1)) (_ : i ∈ Finset.univ) : Integrable (a.loss hp G i) ν :=
    (a.loss_integral hp G i (hw i)).1
  have he (i : Fin (n+1)) (_ : i ∈ Finset.univ) : Integrable (a.projected hp G i) ν := hj i
  have il := (integrable_finset_sum _ hl).const_mul (2:ℝ)
  have im : Integrable (a.rejectedMass G) ν := hm
  have ia := (im.add il).const_mul (1+d)
  have ib := (integrable_finset_sum _ he).const_mul (1+d⁻¹)
  have h0 : ∀ t, 0 ≤ energyTime p G t := fun t =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (ia.add ib)
    (Filter.Eventually.of_forall (a.timed_tail hp G hd))).trans ?_
  simp only [Pi.add_apply] at ia ⊢
  rw [integral_add ia ib,integral_const_mul,integral_const_mul,integral_add im il,
    integral_const_mul,integral_finset_sum _ hl,integral_finset_sum _ he]
  have eq (i) : (∫ t, a.loss hp G i t ∂ν) = ∫ y, a.window hp G i y ∂bergmanLaw (n+1) p :=
    (a.loss_integral hp G i (hw i)).2
  simp_rw [eq]
  exact le_rfl
end ClockData

theorem mazur_mem (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    MemLp (mazurPoly κ P) 2 (bergmanLaw n p) := by
  apply (memLp_two_iff_integrable_sq_norm (mazur_meas κ P).aestronglyMeasurable).mpr
  simp only [mazurPoly,mazur_norm_sq hk]
  exact joint_cont_integrable hp (polynomial_cont hk P)

def polyVector (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :=
  (mazur_mem hp hk P).toLp _

theorem vector_energy (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    energyTime p (polyVector hp hk P) = energyTime p (mazurPoly κ P) := by
  funext t
  letI := angle_law_probability n (exp_pos (-t))
  have h : ∀ᵐ z ∂paired (bergmanLaw n p) (exp (-t)),
      polyVector hp hk P z.1 = mazurPoly κ P z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (mazur_mem hp hk P).coeFn_toLp
  unfold energyTime spinEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [h,(bergman_exchange hp (exp_pos (-t))).quasiMeasurePreserving.ae h] with z h1 h2
  change polyVector hp hk P (spin z.2 z.1) = mazurPoly κ P (spin z.2 z.1) at h2
  unfold spinDiff
  rw [h1,h2]

theorem vector_mass (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    {S : Set (Fin n → ℂ)} (hs : MeasurableSet S) :
    (∫ y in S, ‖polyVector hp hk P y‖^2 ∂bergmanLaw n p) = (polyLaw p κ P).real S := by
  have he : (∫ y in S, ‖polyVector hp hk P y‖^2 ∂bergmanLaw n p) =
      ∫ y in S, polynomialDensity κ P y ∂bergmanLaw n p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (μ := bergmanLaw n p) (s := S)
      (mazur_mem hp hk P).coeFn_toLp] with y hy
    unfold polyVector
    rw [hy,mazurPoly,mazur_norm_sq hk]
    rfl
  have hi : IntegrableOn (polynomialDensity κ P) S (bergmanLaw n p) :=
    (joint_cont_integrable hp (polynomial_cont hk P)).integrableOn
  rw [he,Measure.real,polyLaw,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (polynomial_nonneg κ P)),
    ENNReal.toReal_ofReal (integral_nonneg (polynomial_nonneg κ P))]

#print axioms ClockData.budget
#print axioms vector_energy
#print axioms vector_mass
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def polyClock (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (w : Fin (n+1) → ℂ) (R H : ℝ) (B : Fin (n+1) → OneDisk p)
    (u : Fin (n+1) → DiskHilbert n p) (hu : ∀ i, ‖u i‖ ≤ 1) : ClockData n p :=
  ⟨H,p-1,R,polynomialMarginal p κ P,fun i => (poly_marginal_cont hp hk P i).measurable,w,B,u,hu⟩

theorem clock_mass (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (a : ClockData n p) (t : ℝ) :
    a.rejectedMass (polyVector hp hk P) t =
      (polyLaw p κ P).real {y : Fin (n+1) → ℂ |
        (∏ j, acceptCoord p a.R a.H a.ε (a.g j) (a.w j) (diskK a.w j) t (y j)) = 0} := by
  simp only [rejection_product]
  exact vector_mass hp hk P (rejected_meas a.mg)

theorem polynomial_budget (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
      (∀ i, IntegrableOn (a.projected hp G i) (Ici a.start)) →
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*a.weightedLoss hp G + (1+d⁻¹)*a.projectedTotal hp G) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,_,_,ht⟩ := integrated_rejection hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a hi hj
  have h := ht H hH
  let mass := a.rejectedMass G
  have hm : IntegrableOn mass (Ici a.start) := by
    unfold mass G
    simp_rw [funext (clock_mass hp (hp.trans_le hpk) P a)]
    exact h.1
  have hb := a.budget hp G (show 0 < d from div_pos (sub_pos.mpr hp) (by norm_num)) hm hi hj
  unfold G at hb
  rw [vector_energy,funext (clock_mass hp (hp.trans_le hpk) P a)] at hb
  have hs := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/κ by
    have := hp.trans_le hpk
    exact div_nonneg (by norm_num) (by linarith))
  dsimp only [a,polyClock,ClockData.start,d,G,g,q,L] at hs ⊢
  have h1 := h.2.1
  have h2 := h.2.2
  linarith only [hs,h1,h2]

#print axioms polynomial_budget
end Helson
