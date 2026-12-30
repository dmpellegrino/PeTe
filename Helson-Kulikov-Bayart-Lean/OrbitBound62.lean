import Pair62
import Decrease62
import Jensen62
import RawLower62
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n m : ℕ} {p κ : ℝ}

theorem absorb_gain62 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a D g : X → ℝ} {C b : ℝ} (ia : Integrable a μ) (ma : ∫ x, a x ∂μ = 1)
    (ib : Integrable (fun x => D x + a x*log (a x)) μ)
    (ig : Integrable g μ) (e : ∀ x, g x ≤ D x + a x*log (a x) + (1-a x)*C)
    (j : (∫ x, D x + a x*log (a x) ∂μ) ≤ b) : (∫ x, g x ∂μ) ≤ b := by
  have io : Integrable (fun x => 1-a x) μ := (integrable_const 1).sub ia
  have iz : (∫ x, (1-a x)*C ∂μ) = 0 := by
    rw [integral_mul_const,integral_sub (integrable_const _) ia,ma]
    simp
  refine (integral_mono ig (ib.add (io.mul_const C)) e).trans ?_
  rw [integral_add' ib (io.mul_const C),iz,add_zero]
  exact j

theorem raw_gain62 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) (x : Fin n → ℂ) :
    let a := marg61 p (polynomialDensity κ P) S x
    let Q := maskPoly61 S x P
    sectionGain61 p κ P S x ≤ jointDeficit p (orbitMean (polynomialDensity κ Q)) +
      a*log a + (1-a)*(n*(p/(p-1))) := by
  intro a Q
  rw [gain_raw62 hp hk,orbitGain]
  have h := raw_lower62 hp hk hu Q a (sliceMass61 p κ P S x)
  dsimp only at h
  change jointDeficit p (orbitMean (polynomialDensity κ Q)) - jointDeficit p (polynomialDensity κ Q) ≤ _
  linarith only [h]

theorem combined62 {n : ℕ} {p : ℝ} (hp : 1 < p)
    {F : (Fin n → ℂ) × (Fin n → ℂ) → ℝ} {a : (Fin n → ℂ) → ℝ}
    (cf : Continuous F) (nf : ∀ u, 0 ≤ F u) (ca : Continuous a) (na : ∀ x, 0 ≤ a x)
    (ma : ∫ x, a x ∂bergmanLaw n p = 1) (mf : ∀ x, (∫ y, F (x,y) ∂bergmanLaw n p) = a x)
    {b g : (Fin n → ℂ) → ℝ} (cb : Continuous b)
    (e : (fun y => ∫ x, F (x,y) ∂bergmanLaw n p) = b)
    (ig : Integrable g (bergmanLaw n p))
    (bound : ∀ x, g x ≤ jointDeficit p (fun y => F (x,y)) + a x*log (a x) +
      (1-a x)*(n*(p/(p-1)))) :
    (∫ x, g x ∂bergmanLaw n p) ≤ jointDeficit p b := by
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let D := fun x => jointDeficit p (fun y => F (x,y))
  let C : ℝ := n*(p/(p-1))
  have he := product_ent62 hp cf nf
  have j := jensen62 hp cf nf ca na ma mf he (e.symm ▸ cb)
  rw [e] at j
  have id : Integrable D μ := he.integral_prod_left.neg.sub (integrable_const C)
  have il : Integrable (fun x => a x * log (a x)) μ :=
    joint_cont_integrable hp (continuous_mul_log.comp ca)
  have ib : Integrable (fun x => D x + a x*log (a x)) μ := id.add il
  have ia : Integrable a μ := joint_cont_integrable hp ca
  exact absorb_gain62 (D := D) (C := C) ia ma ib ig bound j

theorem curry62 {n : ℕ} {p : ℝ} (hp : 1 < p)
    (F : (Fin n → ℂ) → (Fin n → ℂ) → ℝ) (a b g : (Fin n → ℂ) → ℝ)
    (cf : Continuous F.uncurry) (nf : ∀ x y, 0 ≤ F x y)
    (ca : Continuous a) (na : ∀ x, 0 ≤ a x)
    (ma : ∫ x, a x ∂bergmanLaw n p = 1) (mf : ∀ x, (∫ y, F x y ∂bergmanLaw n p) = a x)
    (cb : Continuous b) (e : ∀ y, (∫ x, F x y ∂bergmanLaw n p) = b y)
    (ig : Integrable g (bergmanLaw n p))
    (bound : ∀ x, g x ≤ jointDeficit p (F x) + a x*log (a x) + (1-a x)*(n*(p/(p-1)))) :
    (∫ x, g x ∂bergmanLaw n p) ≤ jointDeficit p b :=
  combined62 hp cf (fun u => nf u.1 u.2) ca na ma mf cb (funext e) ig bound

theorem orbit_bound62 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (S : Finset (Fin n)) :
    (∫ x, sectionGain61 p κ P S x ∂bergmanLaw n p) ≤ setLoss61 p κ P Sᶜ := by
  unfold setLoss61
  exact curry62 hp (fun x => orbitMean (polynomialDensity κ (maskPoly61 S x P)))
    (marg61 p (polynomialDensity κ P) S) (marg61 p (polynomialDensity κ P) Sᶜ)
    (sectionGain61 p κ P S) (raw_orbit_cont62 hk P S)
    (fun x => orbit_nonneg (polynomial_nonneg κ (maskPoly61 S x P)))
    (marg61_cont hp (polynomial_cont hk P) S) (marg61_nonneg p (polynomial_nonneg κ P) S)
    ((marg61_mass hp (polynomial_cont hk P) S).trans hn)
    (fun x => (orbit_mass hp (polynomial_cont hk (maskPoly61 S x P))
      (polynomial_nonneg κ _)).trans (sliceMass61 p κ P S x))
    (marg61_cont hp (polynomial_cont hk P) Sᶜ) (section_orbit61 hp hk hm S)
    (gain_integrable62 hp hk P S) (raw_gain62 hp hk hu P S)

#print axioms orbit_bound62

theorem average62 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    chooseAvg (sampleRate p) (List.finRange n)
      (fun U => ∫ x, sectionPair61 p κ P Uᶜ x ∂bergmanLaw n p) ≤
      2*jointDeficit p (polynomialDensity κ P) + multiplierConstant*log (exp 1/(p-1)) :=
  section_average61 hp hk hu P hn (decreasing62 hp (hp.trans_le hk) P)
    (pair_int62 hp (hp.trans_le hk) P) (gain_integrable62 hp (hp.trans_le hk) P)
    (orbit_bound62 hp (hp.trans_le hk) hu P hm hn)

#print axioms average62
end Helson
