import FarmerJohnson.FiniteWeakDuality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The final numerical limiting step in the lattice-box argument.
Taking L=h² gives λ=1−1/h, division by h and passage to the limit
give linear p-admissibility, conditionally on the box estimates. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open Filter
namespace FarmerJohnson.LinearRecovery

def squareBoxLambda (h : ℕ) : ℝ := 1-(h:ℝ)/((h^2:ℕ):ℝ)

theorem squareBoxLambda_eq (h : ℕ) (hh : 2≤h) :
    squareBoxLambda h = 1-(h:ℝ)⁻¹ := by
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  unfold squareBoxLambda
  push_cast
  field_simp [h0]
  ring

/-- The numerical inequality of the manuscript, with arbitrary fixed
dimension factors, converges to N ≤ C when L=h². -/
theorem square_box_limit (p N C D d : ℝ) (hp : 0 < p)
    (hbox : ∀ h : ℕ, 2≤h →
      (h:ℝ)*(squareBoxLambda h)^(1/p)*N ≤
        C*((h:ℝ)+2*D*(d*squareBoxLambda h)^(1/p))) :
    N ≤ C := by
  have hInv : Tendsto (fun h : ℕ => (h:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let lam := fun h : ℕ => 1-(h:ℝ)⁻¹
  have hLam : Tendsto lam atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hconst.sub hInv
    simpa only [sub_zero] using h
  have hpow : Tendsto (fun h => (lam h)^(1/p)) atTop (𝓝 1) := by
    have h := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1/p)).tendsto 1).comp hLam
    simpa only [Function.comp_def,Real.one_rpow] using h
  have hdLam : Tendsto (fun h => d*lam h) atTop (𝓝 d) := by
    simpa only [mul_one] using hLam.const_mul d
  have hdpow : Tendsto (fun h => (d*lam h)^(1/p)) atTop (𝓝 (d^(1/p))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1/p)).tendsto d).comp hdLam
  have hErr : Tendsto (fun h => 2*D*(d*lam h)^(1/p)*(h:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hdpow.const_mul (2*D)).mul hInv
  have hL : Tendsto (fun h => (lam h)^(1/p)*N) atTop (𝓝 N) := by
    simpa only [one_mul] using hpow.mul_const N
  have hR : Tendsto (fun h => C*(1+2*D*(d*lam h)^(1/p)*(h:ℝ)⁻¹)) atTop (𝓝 C) := by
    simpa only [add_zero,mul_one] using (hErr.const_add 1).const_mul C
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [eventually_ge_atTop (2:ℕ)] with h hh
  have hpos : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have hb := hbox h hh
  rw [squareBoxLambda_eq h hh] at hb
  change (h:ℝ)*(lam h)^(1/p)*N ≤ C*((h:ℝ)+2*D*(d*lam h)^(1/p)) at hb
  apply (mul_le_mul_right hpos).mp
  rw [show C*(1+2*D*(d*lam h)^(1/p)*(h:ℝ)⁻¹)*(h:ℝ) =
      C*((h:ℝ)+2*D*(d*lam h)^(1/p)) by field_simp [hpos.ne']]
  convert hb using 1
  ring

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- This is precisely the manuscript's scalar/vector box inequality,
evaluated at L=h². The q=∞ dimension factor is automatically 1 because
q.toReal=0 and the real power has exponent 1/0=0. -/
def SquareBoxEstimate (U : X →L[ℝ] Y) (p K : ℝ) (q : ℝ≥0∞) [Fact (1≤q)] : Prop :=
  ∀ (d : ℕ) (x : Fin d → X) (h : ℕ), 2≤h →
    (h:ℝ)*(squareBoxLambda h)^(1/p)*linearNumerator U x p ≤
      K*‖synthesis q x‖*((h:ℝ)+2*(d:ℝ)^(1/q.toReal)*((d:ℝ)*squareBoxLambda h)^(1/p))

theorem linearAdmissible_of_squareBox_finite (U : X →L[ℝ] Y) (p K : ℝ) (q : ℝ≥0∞)
    [Fact (1≤q)] (hpq : p.HolderConjugate q.toReal) (hbox : SquareBoxEstimate U p K q) :
    LinearAdmissible U p K := by
  intro d x
  have hb := square_box_limit p (linearNumerator U x p) (K*‖synthesis q x‖)
    ((d:ℝ)^(1/q.toReal)) d hpq.pos (hbox d x)
  rwa [synthesis_norm_eq_weakNorm_finite q x p hpq] at hb

theorem linearAdmissible_of_squareBox_endpoint (U : X →L[ℝ] Y) (K : ℝ)
    (hbox : SquareBoxEstimate U 1 K ∞) : LinearAdmissible U 1 K := by
  intro d x
  have hb := square_box_limit 1 (linearNumerator U x 1) (K*‖synthesis ∞ x‖)
    ((d:ℝ)^(1/(∞:ℝ≥0∞).toReal)) d zero_lt_one (hbox d x)
  rwa [synthesis_norm_eq_weakNorm_infty x] at hb

/-- The numerical box estimates for the conjugate exponent recover
linear admissibility for every p≥1, including the endpoint. -/
theorem linearAdmissible_of_squareBox_estimates (U : X →L[ℝ] Y) (p K : ℝ) (hp : 1≤p)
    (hbox : ∀ (q : ℝ≥0∞) [Fact (1≤q)], (p.HolderConjugate q.toReal ∨ p=1 ∧ q=∞) →
      SquareBoxEstimate U p K q) : LinearAdmissible U p K := by
  by_cases hp1 : p=1
  · subst p
    exact linearAdmissible_of_squareBox_endpoint U K (hbox ∞ (Or.inr ⟨rfl,rfl⟩))
  · have hp' : 1<p := lt_of_le_of_ne hp (Ne.symm hp1)
    let r := p/(p-1)
    have hpr : p.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hp').mpr rfl
    let q := ENNReal.ofReal r
    have hr : 1<r := (Real.holderConjugate_iff.mp hpr.symm).1
    have hq : 1≤q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hr.le
    letI : Fact (1≤q) := ⟨hq⟩
    have hqr : q.toReal=r := ENNReal.toReal_ofReal (by linarith)
    have hpq : p.HolderConjugate q.toReal := by rwa [hqr]
    exact linearAdmissible_of_squareBox_finite U p K q hpq (hbox q (Or.inl hpq))

end FarmerJohnson.LinearRecovery
end

#print axioms FarmerJohnson.LinearRecovery.squareBoxLambda_eq
#print axioms FarmerJohnson.LinearRecovery.square_box_limit
#print axioms FarmerJohnson.LinearRecovery.linearAdmissible_of_squareBox_finite
#print axioms FarmerJohnson.LinearRecovery.linearAdmissible_of_squareBox_endpoint
#print axioms FarmerJohnson.LinearRecovery.linearAdmissible_of_squareBox_estimates
