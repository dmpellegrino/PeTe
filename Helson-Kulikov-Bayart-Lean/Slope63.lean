import Averaged62
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n m : ℕ} {p r κ Z : ℝ}

def rawEnt63 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∫ y, ent (polynomialDensity κ P y) (∏ j, diskV p (y j)) ∂bergmanLaw n p

theorem entropy63 (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (Z : ℝ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) (hz : 0 < Z) :
    rawEnt63 p κ P = Z*log Z - Z*(jointDeficit p (fun y => polynomialDensity κ P y/Z) +
      n*(p/(p-1))) := by
  let q := polynomialDensity κ P
  let V := fun y : Fin n → ℂ => ∏ j, diskV p (y j)
  let c := (n:ℝ)*(p/(p-1))
  have hq := polynomial_nonneg κ P
  have iq := joint_cont_integrable hp (polynomial_cont hk P)
  let Q := normPoly61 κ Z P
  let g := polynomialDensity κ Q
  have ig := joint_ent_integrable hp (polynomial_cont hk Q) (polynomial_nonneg κ Q)
  have eq : (∫ y, ent (q y) (V y) ∂bergmanLaw n p) =
      Z * (∫ y, ent (g y) (V y) ∂bergmanLaw n p) + Z * log Z := by
    calc
      _ = ∫ y, Z * ent (g y) (V y) + q y * log Z ∂bergmanLaw n p := by
        apply integral_congr_ae
        filter_upwards [interior_ae n hp] with y hy
        have hv : 0 < V y := Finset.prod_pos fun j _ => diskV_pos p (hy j)
        have e : g y = q y/Z := normPoly61_density hk hz P y
        by_cases h : q y = 0
        · simp [ent,e,h]
        rw [ent,ent,e,show q y / Z * V y = q y * V y / Z by ring,log_div (mul_ne_zero h hv.ne') hz.ne',← mul_assoc,
          mul_div_cancel₀ _ hz.ne']
        ring
      _ = _ := by
        have hi : Integrable (fun y => ent (g y) (V y)) (bergmanLaw n p) := ig
        rw [integral_add (hi.const_mul Z) (iq.mul_const (log Z)),integral_const_mul,integral_mul_const,hn]
  have e : (fun y => polynomialDensity κ P y/Z) = g := (funext (normPoly61_density hk hz P)).symm
  rw [e]
  change (∫ y, ent (q y) (V y) ∂bergmanLaw n p) = Z*log Z -
    Z*(-(∫ y, ent (g y) (V y) ∂bergmanLaw n p) - c + c)
  rw [eq]
  ring

def massSlope63 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (Z : ℝ) :=
  (rawEnt63 p κ P + Z*(n*(p/(p-1))) + weightedPair62 p κ P/2)/p

theorem slope63 (hr : 1 ≤ r) (hp : 1 < p) (hu : r*p ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    {F : ℝ → ℝ} (hn : ∫ y, polynomialDensity (r*p) P y ∂bergmanLaw n p = F p)
    (hz : 0 < F p) (hd : HasDerivAt F (massSlope63 p (r*p) P (F p)) p) :
    ∃ d : ℝ, HasDerivAt (fun t => log (F t)/(r*t)) d p ∧
      r*p^2*d ≤ multiplierConstant/2 * log (exp 1/(p-1)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hk := le_mul_of_one_le_left hp0.le hr
  have h := averaged_multiplier62 hp hk hu P hm hn hz
  refine ⟨_, (hd.log hz.ne').div ((hasDerivAt_id' p).const_mul r) (by positivity),?_⟩
  have e := entropy63 hp (hp.trans_le hk) P (F p) hn hz
  generalize jointDeficit p (fun y => polynomialDensity (r*p) P y / F p) = D at *
  unfold massSlope63
  rw [e]
  refine le_trans (b := -D + (weightedPair62 p (r*p) P / F p)/2) ?_ (by linarith only [h])
  apply le_of_eq
  field_simp
  ring

#print axioms slope63
end Helson
