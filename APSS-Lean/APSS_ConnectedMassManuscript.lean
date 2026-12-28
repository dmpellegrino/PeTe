module
public import APSS_MassDuality
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1000000

theorem mass_conjugate_parameters {p q t v : ℝ}
    (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hpq : p ≤ q) (hq2 : q < 2) :
    v ≤ t ∧ 1 ≤ 1/p+1/v ∧ 2*q ≤ 4*t/v ∧ 2*t ≤ 4*t/p ∧ 2 < t := by
  have hp := hpt.left_pos
  have hq := hqv.left_pos
  have ht := hpt.right_pos
  have hv := hqv.right_pos
  have hi : 1/q ≤ 1/p := div_le_div_of_nonneg_left zero_le_one hp hpq
  have hpi : 1/p+1/t = 1 := by simpa [one_div] using hpt.inv_add_inv_eq_one
  have hqi : 1/q+1/v = 1 := by simpa [one_div] using hqv.inv_add_inv_eq_one
  have hvt : v ≤ t := by
    have h : 1/t ≤ 1/v := by linarith
    exact (div_le_div_iff_of_pos_left one_pos ht hv).mp h
  have hf1 : 2*q ≤ 4*t/v := by
    apply (le_div_iff₀ hv).mpr
    nlinarith [mul_le_mul_of_nonneg_right hvt (by norm_num : 0 ≤ (4:ℝ)),
      mul_le_mul_of_nonneg_right hq2.le (by positivity : 0 ≤ 2*v)]
  have hf2 : 2*t ≤ 4*t/p := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_left (hpq.trans hq2.le) (by positivity : 0 ≤ 2*t)]
  have ht2 : 2 < t := by
    have hh : 1/2 < 1/p := div_lt_div_of_pos_left one_pos hp (hpq.trans_lt hq2)
    have hh' : 1/t < 1/2 := by linarith
    exact (div_lt_div_iff_of_pos_left one_pos ht (by norm_num : 0 < (2:ℝ))).mp hh'
  exact ⟨hvt,by linarith,hf1,hf2,ht2⟩

/-- Exact scale separation for R=exp(theta*u/2) and H=ceil(8t/theta). -/
theorem mass_dyadic_parameters {t θ u : ℝ} (_ht : 0 < t) (hθ : 0 < θ) (hu : 0 < u) :
    let R := Real.exp (θ*u/2)
    let H := ⌈8*t/θ⌉₊
    1 < R ∧ R⁻¹^H ≤ Real.exp (-4*t*u) := by
  intro R H
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  refine ⟨hR,?_⟩
  have hceil : 8*t/θ ≤ (H:ℝ) := Nat.le_ceil _
  have ha : 8*t ≤ (H:ℝ)*θ := (div_le_iff₀ hθ).mp hceil
  dsimp [R]
  rw [← Real.exp_neg,← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right ha hu.le]

/-- The numerical coefficient in the full mass bound, made dimension-free. -/
theorem mass_coefficient_bound {q t θ : ℝ} (hq : 1 < q) (hq2 : q ≤ 2)
    (ht : 2 < t) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    let H := ⌈8*t/θ⌉₊
    ((H:ℝ)+2)^(1/t)+((H:ℝ)+2)^(1/q)+2 ≤ 24*(t/θ)^(1/q) := by
  intro H
  let a := t/θ
  have ha : 1 ≤ a := (le_div_iff₀ hθ).mpr (by linarith)
  have h1 : 1 ≤ (H:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have hceil : (H:ℝ) ≤ 8*t/θ+1 := by
    have H' := Nat.ceil_le_floor_add_one (8*t/θ)
    have H'' : (H:ℝ) ≤ (⌊8*t/θ⌋₊:ℝ)+1 := by exact_mod_cast H'
    linarith [Nat.floor_le (show 0 ≤ 8*t/θ by positivity)]
  have hH : (H:ℝ)+2 ≤ 11*a := by
    have he : 8*t/θ = 8*a := by dsimp [a]; ring
    rw [he] at hceil
    linarith
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := by linarith
  have hi : 1/t ≤ 1/q := div_le_div_of_nonneg_left zero_le_one hq0 (by linarith)
  have hX : ((H:ℝ)+2)^(1/t) ≤ ((H:ℝ)+2)^(1/q) := Real.rpow_le_rpow_of_exponent_le h1 hi
  have hY : ((H:ℝ)+2)^(1/q) ≤ 11*a^(1/q) := by
    have H' := Real.rpow_le_rpow (by positivity) hH (by positivity : 0 ≤ 1/q)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (11:ℝ)) (by linarith)] at H'
    have h11 : (11:ℝ)^(1/q) ≤ 11 := by
      have he : 1/q ≤ 1 := (div_le_iff₀ hq0).mpr (by linarith)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 11) he
    exact H'.trans (mul_le_mul_of_nonneg_right h11 (Real.rpow_nonneg (by linarith) _))
  have hA : 1 ≤ a^(1/q) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) ha (by positivity : 0 ≤ 1/q)
  change _ ≤ 24*a^(1/q)
  linarith

/-- The connected mass lemma at the precise dyadic parameters of V68. All
quantities are concrete finite matrices and power-ball tests. -/
theorem connected_mass_manuscript {m n : ℕ} (B M : Fin m → Fin n → ℝ)
    {p q u V : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u)
    (hV : 0 ≤ V) (hSupport : ∀ i j, B i j = 0 → M i j = 0)
    (hcol : ∀ j, ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u))
    (hrow : ∀ i, ((rowSupport B i).card : ℝ) ≤ Real.exp (2*(p/(p-1))*u))
    (htests₁ : columnMassTests B M p (q/(q-1)) (Real.exp ((1-q/2)*u/2)) V)
    (htests₂ : columnMassTests (fun j i => B i j) (fun j i => M i j)
      (q/(q-1)) p (Real.exp ((1-q/2)*u/2)) V) :
    matrixOperator p q M ≤ 24*((p/(p-1))/(1-q/2))^(1/q)*V := by
  let t := p/(p-1)
  let v := q/(q-1)
  let θ := 1-q/2
  let R := Real.exp (θ*u/2)
  let H := ⌈8*t/θ⌉₊
  have hq : 1 < q := hp.trans_le hpq
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  obtain ⟨hvt,hpv,hfar₁,hfar₂,ht2⟩ := mass_conjugate_parameters hpt hqv hpq hq2
  obtain ⟨hR,hsep⟩ := mass_dyadic_parameters (t := t) (θ := θ) (u := u) hpt.right_pos hθ hu
  have hcoef := mass_coefficient_bound hq hq2.le ht2 hθ hθ1
  have hC : 0 ≤ 24*(t/θ)^(1/q)*V := by positivity
  change matrixOperator p q M ≤ 24*(t/θ)^(1/q)*V
  apply matrixOperator_le_of_massBilinear M hpt.left_pos hqv hC
  intro x y hx hy
  exact (connected_mass_bilinear B M hSupport hpt hqv hpq hq2 hvt hu.le hR H hsep hpv hfar₁ hfar₂
    hV hcol hrow htests₁ htests₂ x y hx hy).trans (mul_le_mul_of_nonneg_right hcoef hV)

#print axioms mass_conjugate_parameters
#print axioms mass_dyadic_parameters
#print axioms mass_coefficient_bound
#print axioms connected_mass_manuscript
end APSS
