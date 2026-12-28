import FarmerJohnson.ZZZZLatticeVector
import Mathlib.Analysis.MeanInequalities

/-! The gradient bound in the continuous box estimate: the coordinate
coefficients of a norm-one functional on ℓq have p-energy at most one,
including the endpoint q=∞, p=1. -/
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace FarmerJohnson.BoxDualNorm
open LatticeVector

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def signed (a t : ℝ) : ℝ := if 0≤a then t else -t

theorem signed_mul (a t : ℝ) : a*signed a t = |a| *t := by
  unfold signed
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    ring

theorem signed_abs (a t : ℝ) (ht : 0≤t) : |signed a t|=t := by
  unfold signed
  split_ifs <;> simp [abs_of_nonneg ht]

omit [Nonempty ι] in
/-- Finite duality for conjugate real exponents. -/
theorem coefficients_powered_le_one (q : ℝ≥0∞) [Fact (1≤q)] (p : ℝ)
    (hpq : p.HolderConjugate q.toReal) (c : ι → ℝ)
    (h : ∀ z : Vec q ι, |∑ j, c j*z j| ≤ ‖z‖) :
    ∑ j, |c j|^p ≤ 1 := by
  let f : ι → ℝ≥0 := fun j => ⟨|c j|,abs_nonneg _⟩
  obtain ⟨g,hg,hfg⟩ := (NNReal.isGreatest_Lp Finset.univ f hpq).1
  have hg' : (∑ j, (g j:ℝ)^q.toReal) ≤ 1 := by exact_mod_cast hg
  let z : Vec q ι := vec q (fun j => signed (c j) (g j:ℝ))
  have hz : ‖z‖≤1 := by
    rw [PiLp.norm_eq_sum hpq.symm.pos]
    have he : (∑ j, ‖z j‖^q.toReal)=(∑ j, (g j:ℝ)^q.toReal) := by
      apply Finset.sum_congr rfl
      intro j hj
      change |signed (c j) (g j:ℝ)|^q.toReal=(g j:ℝ)^q.toReal
      rw [signed_abs _ _ (g j).coe_nonneg]
    rw [he]
    exact Real.rpow_le_one (by positivity) hg' (by positivity)
  have hfg' : (∑ j, |c j| *(g j:ℝ)) = (∑ j, |c j|^p)^(1/p) := by
    have hfgR := congrArg (fun a : ℝ≥0 => (a:ℝ)) hfg
    simpa [f, NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_mul] using hfgR
  have he : (∑ j, c j*z j) = (∑ j, |c j| *(g j:ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact signed_mul _ _
  have hh := (h z).trans hz
  rw [he, hfg', abs_of_nonneg (by positivity)] at hh
  have hh' := Real.rpow_le_rpow (show 0 ≤ (∑ j, |c j|^p)^(1/p) by positivity) hh hpq.nonneg
  rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hpq.ne_zero, Real.rpow_one, Real.one_rpow] at hh'

/-- Endpoint duality, ℓ∞ against ℓ₁. -/
theorem coefficients_abs_le_one (c : ι → ℝ)
    (h : ∀ z : Vec ∞ ι, |∑ j, c j*z j| ≤ ‖z‖) :
    ∑ j, |c j| ≤ 1 := by
  let z : Vec ∞ ι := vec ∞ (fun j => signed (c j) 1)
  have hz : ‖z‖≤1 := by
    rw [PiLp.norm_eq_ciSup]
    apply ciSup_le
    intro j
    change |signed (c j) 1|≤1
    rw [signed_abs _ _ zero_le_one]
  have hh := (h z).trans hz
  have he : (∑ j, c j*z j)=∑ j, |c j| := by
    apply Finset.sum_congr rfl
    intro j hj
    change c j*signed (c j) 1=|c j|
    rw [signed_mul,mul_one]
  rwa [he, abs_of_nonneg (by positivity)] at hh

/-- A vector with each coordinate bounded by one has the requisite
dimension-dependent floor error, in the finite-q and endpoint cases. -/
theorem norm_floor_bound (q : ℝ≥0∞) [Fact (1≤q)] (z : Vec q ι)
    (hz : ∀ i, ‖z i‖≤1) :
    ‖z‖ ≤ if q=∞ then 1 else (Fintype.card ι:ℝ)^(1/q.toReal) := by
  by_cases hq : q=∞
  · subst q
    simp only [if_pos rfl, PiLp.norm_eq_ciSup]
    exact ciSup_le hz
  · rw [if_neg hq]
    have hq0 : q≠0 := by
      have h1 : 1≤q := Fact.out
      intro he
      rw [he] at h1
      norm_num at h1
    have hpos : 0<q.toReal := ENNReal.toReal_pos hq0 hq
    rw [PiLp.norm_eq_sum hpos]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    calc
      _ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum fun i _ => Real.rpow_le_one (norm_nonneg _) (hz i) hpos.le
      _ = _ := by simp

end FarmerJohnson.BoxDualNorm

#print axioms FarmerJohnson.BoxDualNorm.coefficients_powered_le_one
#print axioms FarmerJohnson.BoxDualNorm.coefficients_abs_le_one
#print axioms FarmerJohnson.BoxDualNorm.norm_floor_bound
