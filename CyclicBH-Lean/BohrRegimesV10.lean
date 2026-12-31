import BohrAsymptoticV10

namespace CyclicBH
open Filter Topology

noncomputable def bohrSqrtScale (q n d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) / (Real.exp 1 * ((q : ℝ)-1) * n))

lemma bohrLogFactor_limit (d : ℕ → ℕ) {a : ℝ}
    (hlog : Tendsto (fun n : ℕ => Real.log n / (d n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (2 * (d n : ℝ)))) atTop
      (𝓝 (Real.exp (a/2))) := by
  have H := Real.continuous_exp.continuousAt.tendsto.comp (hlog.div_const 2)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  change Real.exp (Real.log n / (d n : ℝ) / 2) = _
  rw [Real.rpow_def_of_pos hn']
  congr 1
  ring

theorem bohrSqrtRegime (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ)/n) atTop (𝓝 0)) {a : ℝ}
    (hlog : Tendsto (fun n : ℕ => Real.log n / (d n : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) /
      bohrSqrtScale q n (d n)) atTop (𝓝 (Real.exp (a/2))) := by
  have H := (bohrAsymptotic q hq d hd hsmall).mul (bohrLogFactor_limit d hlog)
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), hd.eventually (eventually_gt_atTop (0 : ℕ))] with n hn hdn
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < (q : ℝ)-1 := by linarith
  have hs : 0 < bohrSqrtScale q n (d n) := by unfold bohrSqrtScale; positivity
  have hp : 0 < (n : ℝ) ^ (1/(2*(d n : ℝ))) := by positivity
  have he : bohrScale q n (d n) =
      ((n : ℝ) ^ (1/(2*(d n : ℝ)))) * bohrSqrtScale q n (d n) := rfl
  rw [he]
  field_simp

theorem bohrSuperlog (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ)/n) atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => Real.log n / (d n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) /
      bohrSqrtScale q n (d n)) atTop (𝓝 1) := by
  simpa using bohrSqrtRegime q hq d hd hsmall hlog

theorem bohrLogRegime (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ)/n) atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) /
      bohrSqrtScale q n (d n)) atTop (𝓝 (Real.exp (1/(2*τ)))) := by
  have hinv : Tendsto (fun n : ℕ => Real.log n / (d n : ℝ)) atTop (𝓝 τ⁻¹) :=
    by simpa only [inv_div] using hlog.inv₀ hτ.ne'
  have H := bohrSqrtRegime q hq d hd hsmall hinv
  have he : τ⁻¹ / 2 = 1 / (2 * τ) := by field_simp
  rwa [he] at H

/-- The critical logarithmic scale (6.10). -/
theorem bohrCritical (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (d n : ℝ)/n) atTop (𝓝 0))
    (hlog : Tendsto (fun n : ℕ => (d n : ℝ) / Real.log n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => homogeneousBohrRadius q n (d n) /
      Real.sqrt (Real.log n / (((q : ℝ)-1) * n))) atTop (𝓝 1) := by
  have hR := bohrLogRegime q hq d hd one_pos hsmall hlog
  have he : (1:ℝ)/(2*1) = 1/2 := by ring
  rw [he] at hR
  have hS := (hlog.div_const (Real.exp 1)).sqrt
  have H := hR.mul hS
  have hlim : Real.exp (1/2) * Real.sqrt (1 / Real.exp 1) = 1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity),
      Real.log_div one_ne_zero (Real.exp_pos 1).ne', Real.log_one, Real.log_exp, ← Real.exp_add]
    norm_num
  rw [hlim] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (2 : ℕ), hd.eventually (eventually_gt_atTop (0 : ℕ))] with n hn hdn
  have hn' : 0 < (n : ℝ) := by positivity
  have hn2 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hd' : 0 < (d n : ℝ) := by positivity
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 0 < (q : ℝ)-1 := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn2
  have h1 : 0 < bohrSqrtScale q n (d n) := by unfold bohrSqrtScale; positivity
  have h2 : 0 < Real.sqrt (Real.log n / (((q : ℝ)-1)*n)) := by positivity
  have hfact : Real.sqrt ((d n : ℝ) / Real.log n / Real.exp 1) *
      Real.sqrt (Real.log n / (((q : ℝ)-1)*n)) = bohrSqrtScale q n (d n) := by
    rw [← Real.sqrt_mul (by positivity)]
    unfold bohrSqrtScale
    congr 1
    field_simp
  have hfact' : Real.sqrt ((d n : ℝ) / Real.log n / Real.exp 1) =
      bohrSqrtScale q n (d n) / Real.sqrt (Real.log n / (((q : ℝ)-1)*n)) :=
    (eq_div_iff h2.ne').2 hfact
  change _ / _ * Real.sqrt ((d n : ℝ) / Real.log n / Real.exp 1) = _
  rw [hfact']
  field_simp

end CyclicBH

#print axioms CyclicBH.bohrLogFactor_limit
#print axioms CyclicBH.bohrSqrtRegime
#print axioms CyclicBH.bohrSuperlog
#print axioms CyclicBH.bohrLogRegime
#print axioms CyclicBH.bohrCritical
