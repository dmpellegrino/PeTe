import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Concrete finite torus grids and character orthogonality.
The grid consists of the Nth roots of unity independently in each
coordinate. All frequency coordinates are reduced modulo N. Exact
orthogonality holds for nonzero integer frequency vectors contained in
the open box (-N,N)^d. -/

open scoped BigOperators

namespace BHProgressions.Grid

/-- The dot product of integer frequencies (reduced modulo N) with
the finite grid coordinates, as an additive homomorphism. -/
def pairing {N d : ℕ} (ν : Fin d → ℤ) : (Fin d → ZMod N) →+ ZMod N where
  toFun x := ∑ i : Fin d, (ν i : ZMod N) * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

/-- Concrete grid point on the d-dimensional complex unit torus. -/
noncomputable def gridPoint {N d : ℕ} [NeZero N]
    (x : Fin d → ZMod N) : Fin d → Circle :=
  fun i => ZMod.toCircle (x i)

/-- The complex Fourier character of frequency ν on this finite grid. -/
noncomputable def frequency {N d : ℕ} [NeZero N] (ν : Fin d → ℤ) :
    AddChar (Fin d → ZMod N) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (pairing ν)

theorem frequency_apply {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    frequency ν x = ZMod.stdAddChar (pairing ν x) := rfl

theorem frequency_norm {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    ‖frequency ν x‖ = 1 := by
  rw [frequency_apply, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem pairing_basis {N d : ℕ} (ν : Fin d → ℤ) (j : Fin d) :
    pairing ν (fun i => if i = j then (1 : ZMod N) else 0) =
      (ν j : ZMod N) := by
  classical
  change (∑ i : Fin d, (ν i : ZMod N) * (if i = j then 1 else 0)) = _
  calc
    _ = (ν j : ZMod N) * (if j = j then 1 else 0) := by
      apply Finset.sum_eq_single j
      · intro i hi hij
        simp [hij]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    _ = (ν j : ZMod N) := by simp

/-- A nonzero coordinate modulo N gives a nontrivial additive character,
as witnessed by the corresponding unit coordinate of the grid. -/
theorem frequency_nontrivial {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (h : ∃ j, (ν j : ZMod N) ≠ 0) :
    frequency (N := N) ν ≠ 1 := by
  obtain ⟨j, hj⟩ := h
  intro heq
  let x : Fin d → ZMod N := fun i => if i = j then 1 else 0
  have hv : frequency ν x = 1 := by rw [heq, AddChar.one_apply]
  rw [frequency_apply] at hv
  have hx : pairing ν x = (ν j : ZMod N) := pairing_basis ν j
  rw [hx] at hv
  apply hj
  apply ZMod.injective_stdAddChar
  simpa only [AddChar.map_zero_eq_one] using hv

/-- Nonzero integers in the open interval (-N,N) cannot vanish modulo N. -/
theorem intCast_nonzero_of_box (N : ℕ) [NeZero N] (a : ℤ)
    (ha : a ≠ 0) (hlo : -(N : ℤ) < a) (hhi : a < (N : ℤ)) :
    (a : ZMod N) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a N).mp h
  have hNp : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hNp
  by_cases hkp : 0 < k
  · have hk1 : 1 ≤ k := by omega
    have hm := mul_le_mul_of_nonneg_left hk1 hN.le
    have hge : (N : ℤ) ≤ a := by simpa only [mul_one, ← hk] using hm
    exact (not_lt_of_ge hge) hhi
  · by_cases hk0 : k = 0
    · exact ha (by simp [hk, hk0])
    · have hk1 : k ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left hk1 hN.le
      have hle : a ≤ -(N : ℤ) := by simpa only [mul_neg, mul_one, ← hk] using hm
      exact (not_lt_of_ge hle) hlo

/-- Exact (unnormalized) finite orthogonality on the bounded integer box. -/
theorem grid_orthogonality {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (hne : ν ≠ 0)
    (hbox : ∀ j, -(N : ℤ) < ν j ∧ ν j < (N : ℤ)) :
    ∑ x : Fin d → ZMod N, frequency ν x = 0 := by
  classical
  have hex : ∃ j, ν j ≠ 0 := by
    by_contra h
    apply hne
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  have hchar := frequency_nontrivial (N := N) ν
    ⟨j, intCast_nonzero_of_box N (ν j) hj (hbox j).1 (hbox j).2⟩
  have hex' : ∃ x : Fin d → ZMod N, frequency ν x ≠ 1 := by
    by_contra! hh
    apply hchar
    ext x
    simpa only [AddChar.one_apply] using hh x
  obtain ⟨x, hx⟩ := hex'
  let σ : (Fin d → ZMod N) ≃ (Fin d → ZMod N) := Equiv.addLeft x
  have hperm := Equiv.sum_comp σ (fun t => frequency ν t)
  have hmul : frequency ν x * (∑ t : Fin d → ZMod N, frequency ν t) =
      ∑ t : Fin d → ZMod N, frequency ν t := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ t : Fin d → ZMod N, frequency ν (σ t) := by
        apply Finset.sum_congr rfl
        intro t _
        change frequency ν x * frequency ν t = frequency ν (x+t)
        rw [AddChar.map_add_eq_mul]
      _ = _ := hperm
  have hzero : (frequency ν x - 1) * (∑ t : Fin d → ZMod N, frequency ν t) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hx)

theorem frequency_zero_apply {N d : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    frequency (0 : Fin d → ℤ) x = 1 := by
  rw [frequency_apply]
  have hz : pairing (0 : Fin d → ℤ) x = 0 := by
    change (∑ i : Fin d, ((0 : Fin d → ℤ) i : ZMod N) * x i) = 0
    simp
  rw [hz, AddChar.map_zero_eq_one]

/-- Exact normalized orthogonality: zero frequency has mean one, all
other frequencies in the open integer box have mean zero. -/
theorem normalized_grid_orthogonality {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ)
    (hbox : ∀ j, -(N : ℤ) < ν j ∧ ν j < (N : ℤ)) :
    (Fintype.card (Fin d → ZMod N) : ℂ)⁻¹ *
      (∑ x : Fin d → ZMod N, frequency ν x) =
      if ν = 0 then 1 else 0 := by
  classical
  by_cases hz : ν = 0
  · rw [if_pos hz, hz]
    simp only [frequency_zero_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hp : 0 < Fintype.card (Fin d → ZMod N) := Fintype.card_pos
    have hc : (Fintype.card (Fin d → ZMod N) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hp)
    exact inv_mul_cancel₀ hc
  · rw [if_neg hz, grid_orthogonality ν hz hbox, mul_zero]

/-- An additive character into a commutative multiplicative monoid
maps a finite sum to the product of its images. -/
theorem char_sum_to_prod {A M I : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (S : Finset I) (f : I → A) :
    ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- A finite-grid character really is the torus monomial with integer
exponents, evaluated on the concrete grid points. -/
theorem circle_monomial_eq {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    ZMod.toCircle (pairing ν x) =
      ∏ i : Fin d, (gridPoint x i) ^ ν i := by
  change ZMod.toCircle (∑ i : Fin d, (ν i : ZMod N) * x i) =
      ∏ i : Fin d, (ZMod.toCircle (x i)) ^ ν i
  rw [char_sum_to_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow]

theorem complex_monomial_eq {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    frequency ν x = ((∏ i : Fin d, (gridPoint x i) ^ ν i : Circle) : ℂ) := by
  rw [frequency_apply, ZMod.stdAddChar_apply, circle_monomial_eq]

/-- Additivity of the pairing in the frequency variable. -/
theorem pairing_add {N d : ℕ} (ν μ : Fin d → ℤ) (x : Fin d → ZMod N) :
    pairing (ν + μ) x = pairing ν x + pairing μ x := by
  change (∑ i : Fin d, ((ν + μ) i : ZMod N) * x i) =
    (∑ i : Fin d, (ν i : ZMod N) * x i) + ∑ i : Fin d, (μ i : ZMod N) * x i
  simp [Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem pairing_neg {N d : ℕ} (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    pairing (-ν) x = -pairing ν x := by
  change (∑ i : Fin d, ((-ν) i : ZMod N) * x i) = -(∑ i : Fin d, (ν i : ZMod N) * x i)
  simp [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem frequency_add {N d : ℕ} [NeZero N]
    (ν μ : Fin d → ℤ) (x : Fin d → ZMod N) :
    frequency (ν + μ) x = frequency ν x * frequency μ x := by
  simp only [frequency_apply, pairing_add, AddChar.map_add_eq_mul]

/-- Complex conjugation is negation of frequency. -/
theorem frequency_neg {N d : ℕ} [NeZero N]
    (ν : Fin d → ℤ) (x : Fin d → ZMod N) :
    frequency (-ν) x = star (frequency ν x) := by
  rw [frequency_apply, pairing_neg, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv]
  change (frequency ν x)⁻¹ = star (frequency ν x)
  exact Complex.inv_eq_conj (frequency_norm ν x)

/-- Frequency identity for extraction of the Fourier coefficient of
a product of a monomial and a conjugate monomial. -/
theorem extraction_frequency {N d : ℕ} [NeZero N]
    (ν μ δ : Fin d → ℤ) (x : Fin d → ZMod N) :
    frequency ν x * star (frequency μ x) * frequency (-δ) x =
      frequency (ν - μ - δ) x := by
  have h : ν + -μ + -δ = ν - μ - δ := by abel
  rw [← frequency_neg, ← frequency_add, ← frequency_add, h]

/-- Orthogonality in precisely the three-frequency form needed for the
double-sum extraction of a coefficient of the energy. -/
theorem normalized_extraction {N d : ℕ} [NeZero N]
    (ν μ δ : Fin d → ℤ)
    (hbox : ∀ j, -(N : ℤ) < (ν - μ - δ) j ∧ (ν - μ - δ) j < (N : ℤ)) :
    (Fintype.card (Fin d → ZMod N) : ℂ)⁻¹ *
      (∑ x : Fin d → ZMod N, frequency ν x * star (frequency μ x) *
        frequency (-δ) x) = if ν - μ = δ then 1 else 0 := by
  classical
  simp_rw [extraction_frequency]
  rw [normalized_grid_orthogonality (ν - μ - δ) hbox]
  simp only [sub_eq_zero]

/-- The constant real weights of the grid sum to one. -/
theorem uniform_weight_sum_one {N d : ℕ} [NeZero N] :
    (∑ _ : Fin d → ZMod N, (Fintype.card (Fin d → ZMod N) : ℝ)⁻¹) = 1 := by
  classical
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : 0 < Fintype.card (Fin d → ZMod N) := Fintype.card_pos
  have hc : (Fintype.card (Fin d → ZMod N) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hp)
  exact mul_inv_cancel₀ hc

/-- The discrete orthogonality hypothesis of the weighted Fourier module
for real constant weights 1/card(grid). -/
theorem uniform_weighted_extraction {N d : ℕ} [NeZero N]
    (ν μ δ : Fin d → ℤ)
    (hbox : ∀ j, -(N : ℤ) < (ν - μ - δ) j ∧ (ν - μ - δ) j < (N : ℤ)) :
    (∑ x : Fin d → ZMod N,
      (((Fintype.card (Fin d → ZMod N) : ℝ)⁻¹ : ℝ) : ℂ) *
        (frequency ν x * star (frequency μ x) * frequency (-δ) x)) =
      if ν - μ = δ then 1 else 0 := by
  classical
  rw [← Finset.mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact normalized_extraction ν μ δ hbox

end BHProgressions.Grid

#print axioms BHProgressions.Grid.frequency_apply
#print axioms BHProgressions.Grid.frequency_norm
#print axioms BHProgressions.Grid.pairing_basis
#print axioms BHProgressions.Grid.frequency_nontrivial
#print axioms BHProgressions.Grid.intCast_nonzero_of_box
#print axioms BHProgressions.Grid.grid_orthogonality
#print axioms BHProgressions.Grid.frequency_zero_apply
#print axioms BHProgressions.Grid.normalized_grid_orthogonality
#print axioms BHProgressions.Grid.char_sum_to_prod
#print axioms BHProgressions.Grid.circle_monomial_eq
#print axioms BHProgressions.Grid.complex_monomial_eq
#print axioms BHProgressions.Grid.pairing_add
#print axioms BHProgressions.Grid.pairing_neg
#print axioms BHProgressions.Grid.frequency_add
#print axioms BHProgressions.Grid.frequency_neg
#print axioms BHProgressions.Grid.extraction_frequency
#print axioms BHProgressions.Grid.normalized_extraction
#print axioms BHProgressions.Grid.uniform_weight_sum_one
#print axioms BHProgressions.Grid.uniform_weighted_extraction
