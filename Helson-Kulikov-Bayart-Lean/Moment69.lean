import Scale68
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real AddCircle Set
attribute [local instance] Real.fact_zero_lt_one

theorem power_moment69 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {m k : ℕ}
    (_hm : 0 < m) (hk : 0 < k) {a : ℝ} (ha : 1 ≤ a) (h : (m:ℝ)/a ≤ k) :
    (haarMass64 (2/a) (P^m))^a ≤ (haarMass64 2 (P^k))^((m:ℝ)/k) := by
  let μ : Measure (Fin n → UnitAddCircle) := Measure.pi (fun _ => haarAddCircle)
  let f := fun x : Fin n → UnitAddCircle => ‖eval (fun i => unit64 (x i)) P‖
  have hf : Continuous f := (P.continuous_eval.comp (continuous_pi
    (fun i => (fourier 1).continuous.comp (continuous_apply i)))).norm
  have hn (x) : 0 ≤ f x := norm_nonneg _
  let q : ℝ := (m:ℝ)/a/k
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one hk0).mpr h
  let G := fun x => f x^((k:ℝ)*2)
  have ng (x) : 0 ≤ G x := Real.rpow_nonneg (hn x) _
  have cg : Continuous G := hf.rpow_const (fun _ => Or.inr (by positivity))
  have cp : Continuous (fun x : ℝ => x^q) := continuous_id.rpow_const (fun _ => Or.inr hq)
  have ig : Integrable G μ := cg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have ip : Integrable ((fun x : ℝ => x^q) ∘ G) μ :=
    (cp.comp cg).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hj := (concaveOn_rpow hq hq1).le_map_integral cp.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => ng x) ig ip
  have hpow := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (ng x) q) hj ha0.le
  rw [← Real.rpow_mul (integral_nonneg ng),
      show q*a = (m:ℝ)/k by unfold q; field_simp; ring] at hpow
  have he (x) : (G x)^q = (f x)^((m:ℝ)*(2/a)) := by
    unfold G q
    rw [← Real.rpow_mul (hn x)]
    congr 1
    field_simp; ring
  simp_rw [he] at hpow
  simp_rw [haarMass64,map_pow,norm_pow,← Real.rpow_natCast_mul (norm_nonneg _)]
  exact hpow

theorem moment_bound69 (n : ℕ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    {a : ℝ} (ha : 1 ≤ a) (h : (m:ℝ)/a ≤ k) :
    (haarMass64 (2/a) ((∑ i : Fin n, (X i : MvPolynomial (Fin n) ℂ))^m))^a ≤
      (haarMass64 2 ((∑ i : Fin n, (X i : MvPolynomial (Fin n) ℂ))^k))^((m:ℝ)/k) :=
  power_moment69 _ hm hk ha h

#print axioms moment_bound69
end Helson
