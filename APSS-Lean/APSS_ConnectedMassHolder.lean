module
public import APSS_ComponentIncidence
public import APSS_MatrixHomogeneity
public import Mathlib.Analysis.MeanInequalities
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 800000

/-- Scalar mass estimate for the near windows. The second input is their
opposing-vector mass, before taking the maximum with the first-vector mass. -/
theorem near_mass_holder {ι : Type*} (S : Finset ι) (a d : ι → ℝ)
    {p t v K : ℝ} (hpt : p.HolderConjugate t) (hv : 0 < v) (hvt : v ≤ t)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hd : ∀ i ∈ S, 0 ≤ d i)
    (hd1 : ∀ i ∈ S, d i ≤ 1)
    (hA : ∑ i ∈ S, (a i)^p ≤ 1) (hD : ∑ i ∈ S, (d i)^v ≤ K)
    (_hK : 0 ≤ K) :
    ∑ i ∈ S, a i * max (d i) ((a i)^(p/v)) ≤ (K+1)^(1/t) := by
  have hp := hpt.left_pos
  have ht := hpt.right_pos
  let b (i : ι) := max (d i) ((a i)^(p/v))
  have hb (i : ι) (hi : i ∈ S) : 0 ≤ b i := (hd i hi).trans (le_max_left _ _)
  have hb1 (i : ι) (hi : i ∈ S) : b i ≤ 1 := by
    have ha1 : (a i)^p ≤ 1 := (Finset.single_le_sum (fun j hj => Real.rpow_nonneg (ha j hj) p) hi).trans hA
    have hx : a i ≤ 1 := by
      by_contra! h
      have hh := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h hp
      rw [Real.one_rpow] at hh
      linarith
    apply max_le (hd1 i hi)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (ha i hi) hx (by positivity : 0 ≤ p/v)
  have hbp (i : ι) (hi : i ∈ S) : (b i)^t ≤ (d i)^v+(a i)^p := by
    calc
      _ ≤ (b i)^v := Real.rpow_le_rpow_of_exponent_ge' (hb i hi) (hb1 i hi) hv.le hvt
      _ ≤ _ := by
        unfold b
        rcases le_total (d i) ((a i)^(p/v)) with h | h
        · rw [max_eq_right h, ← Real.rpow_mul (ha i hi), div_mul_cancel₀ p hv.ne']
          exact le_add_of_nonneg_left (Real.rpow_nonneg (hd i hi) _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (ha i hi) _)
  have hB : ∑ i ∈ S, (b i)^t ≤ K+1 := by
    calc
      _ ≤ ∑ i ∈ S, ((d i)^v+(a i)^p) := Finset.sum_le_sum hbp
      _ = _ + _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add hD hA
  have hH : (∑ i ∈ S, a i * b i) ≤
      (∑ i ∈ S, (a i)^p)^(1/p)*(∑ i ∈ S, (b i)^t)^(1/t) := by
    -- Rewrite absolute values only for indices belonging to S.
    have heA : ∑ i ∈ S, |a i|^p = ∑ i ∈ S, (a i)^p :=
      Finset.sum_congr rfl (fun i hi => by rw [abs_of_nonneg (ha i hi)])
    have heB : ∑ i ∈ S, |b i|^t = ∑ i ∈ S, (b i)^t :=
      Finset.sum_congr rfl (fun i hi => by rw [abs_of_nonneg (hb i hi)])
    simpa only [heA,heB] using Real.inner_le_Lp_mul_Lq S a b hpt
  have hA' : (∑ i ∈ S, (a i)^p)^(1/p) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) p) hA (by positivity : 0 ≤ 1/p)
  have hB' : (∑ i ∈ S, (b i)^t)^(1/t) ≤ (K+1)^(1/t) :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) t) hB (by positivity)
  exact hH.trans ((mul_le_of_le_one_left (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) t) _) hA').trans hB')

/-- For a component, taking p-th and v-th roots of its mass yields the
scalar hypotheses of the previous inequality, and thus the near-window bound. -/
theorem connected_near_mass_holder {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (hL : ∀ j ∈ U, lx j ∈ L) (ly : Fin m → ℕ) (H : ℕ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) {p t v : ℝ}
    (hpt : p.HolderConjugate t) (hv : 0 < v) (hvt : v ≤ t)
    (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1) :
    let a := fun S : Σ _ : ℕ, Finset (Fin n) => (∑ j ∈ S.2, |x j|^p)^(1/p)
    let d := fun S : Σ _ : ℕ, Finset (Fin n) => (∑ i ∈ nearRows B ly H S, |y i|^v)^(1/v)
    ∑ S ∈ levelComponents B U lx L, a S * max (d S) ((a S)^(p/v)) ≤
      ((H:ℝ)+2)^(1/t) := by
  intro a d
  let F := levelComponents B U lx L
  have hp := hpt.left_pos
  have hA (S : Σ _ : ℕ, Finset (Fin n)) : (a S)^p = ∑ j ∈ S.2, |x j|^p := by
    dsimp [a]; rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one]
  have hD (S : Σ _ : ℕ, Finset (Fin n)) : (d S)^v = ∑ i ∈ nearRows B ly H S, |y i|^v := by
    dsimp [d]; rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hv.ne',Real.rpow_one]
  have hA0 : (∑ S ∈ F, (a S)^p) ≤ 1 := by
    simp_rw [hA]
    rw [show F = levelComponents B U lx L from rfl,levelComponents_mass B U lx L hL]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun j _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans hx
  have hD0 : (∑ S ∈ F, (d S)^v) ≤ (H:ℝ)+1 := by
    simp_rw [hD]
    have he := nearRows_weighted_mass B U lx L ly H (fun i => |y i|^v)
      (fun i => Real.rpow_nonneg (abs_nonneg _) _)
    push_cast at he
    exact he.trans (mul_le_of_le_one_right (by positivity) hy)
  have hd1 (S : Σ _ : ℕ, Finset (Fin n)) (_ : S ∈ F) : d S ≤ 1 := by
    have hh := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (nearRows B ly H S))
      (fun i _ _ => Real.rpow_nonneg (abs_nonneg (y i)) v)).trans hy
    simpa only [d,Real.one_rpow] using Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (y i)) v) hh (by positivity : 0 ≤ 1/v)
  have H' := near_mass_holder F a d hpt hv hvt (fun i _ => by dsimp [a]; positivity)
    (fun i _ => by dsimp [d]; positivity) hd1 hA0 hD0 (by positivity : 0 ≤ (H:ℝ)+1)
  simpa only [show (H:ℝ)+1+1=(H:ℝ)+2 by ring] using H'

#print axioms near_mass_holder
#print axioms connected_near_mass_holder
end APSS
