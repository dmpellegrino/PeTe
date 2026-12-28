import BHProgressions.ZBlaschkeTensor

/-! Centered tensor moments and the Chebyshev lower bound for the
Blaschke--Fejér band mass. All estimates use finite Cartesian boxes;
no independence or probability assumption is added. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace BHProgressions.BlaschkeMass
open Blaschke

local instance (σ : Type*) : DecidableEq σ := Classical.decEq σ

variable {ι : Type*} [Fintype ι]

private theorem geometric_decay (k : ℕ) :
    Tendsto (fun M : ℕ => (M : ℝ)^k * (1/2 : ℝ)^M) atTop (𝓝 0) :=
  tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)

theorem mass1_tendsto :
    Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, (coeff j)^2) atTop (𝓝 1) := by
  have ht : Tendsto (fun M : ℕ => (1/2 : ℝ)^M) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using geometric_decay 0
  have hs := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  simpa only [coeff_sq_partial_sum, sub_zero] using hs

theorem centered_first_moment (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j : ℝ)-1)*(coeff j)^2) =
      -(M : ℝ)*(1/2 : ℝ)^M := by
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, coeff_first_moment,
    coeff_sq_partial_sum]
  ring

theorem centered_second_moment (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j : ℝ)-1)^2*(coeff j)^2) =
      2-((M : ℝ)^2+2)*(1/2 : ℝ)^M := by
  calc
    _ = ∑ j ∈ Finset.range M, ((j : ℝ)^2*(coeff j)^2 -
        2*((j : ℝ)*(coeff j)^2) + (coeff j)^2) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        coeff_second_moment, coeff_first_moment, coeff_sq_partial_sum]
      ring

theorem centered_first_tendsto :
    Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, ((j : ℝ)-1)*(coeff j)^2)
      atTop (𝓝 0) := by
  have ht := (geometric_decay 1).neg
  simpa only [centered_first_moment, pow_one, neg_mul, neg_zero] using ht

theorem centered_second_tendsto :
    Tendsto (fun M : ℕ => ∑ j ∈ Finset.range M, ((j : ℝ)-1)^2*(coeff j)^2)
      atTop (𝓝 2) := by
  have ht0 : Tendsto (fun M : ℕ => (1/2 : ℝ)^M) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using geometric_decay 0
  have ht := (tendsto_const_nhds (x := (2:ℝ))).sub
    ((geometric_decay 2).add ((tendsto_const_nhds (x := (2:ℝ))).mul ht0))
  have hfun : (fun M : ℕ => 2-((M : ℝ)^2+2)*(1/2 : ℝ)^M) =
      (fun M : ℕ => 2-((M : ℝ)^2*(1/2 : ℝ)^M+2*(1/2 : ℝ)^M)) := by
    funext M
    ring
  simpa only [centered_second_moment, hfun, mul_zero, add_zero, sub_zero] using ht

/-- Exact finite tensor mass tends to one for any fixed number of coordinates. -/
theorem tensor_mass_tendsto :
    Tendsto (fun M : ℕ => ∑ α ∈ taylorBox ι M, (productCoeff α)^2) atTop (𝓝 1) := by
  have ht0 : Tendsto (fun M : ℕ => (1/2 : ℝ)^M) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using geometric_decay 0
  have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub ht0).pow (Fintype.card ι)
  simpa only [tensor_mass_box, sub_zero, one_pow] using hs

section Pairs

/-- The contribution to the tensor mass from the two centered coordinates. -/
def pairMoment (i j : ι) (M : ℕ) : ℝ :=
  ∑ α ∈ taylorBox ι M, ((α i : ℝ)-1)*((α j : ℝ)-1)*(productCoeff α)^2

def pairFactor (i j k : ι) (n : ℕ) : ℝ :=
  (coeff n)^2 * (if k = i then (n : ℝ)-1 else 1) *
    (if k = j then (n : ℝ)-1 else 1)

def pairLimit (i j k : ι) : ℝ :=
  if k = i then (if k = j then 2 else 0) else (if k = j then 0 else 1)

/-- Exact product representation of every finite pair moment. -/
theorem pairMoment_eq_product (i j : ι) (M : ℕ) :
    pairMoment i j M = ∏ k : ι, ∑ n ∈ Finset.range M, pairFactor i j k n := by
  unfold pairMoment
  calc
    _ = ∑ α ∈ taylorBox ι M, ∏ k : ι, pairFactor i j k (α k) := by
      refine Finset.sum_congr rfl (fun α _ => ?_)
      unfold pairFactor productCoeff
      rw [← Finset.prod_pow]
      simp only [Finset.prod_mul_distrib]
      have hi : (∏ k : ι, if k = i then (α k : ℝ)-1 else 1) = (α i : ℝ)-1 := by
        simp
      have hj : (∏ k : ι, if k = j then (α k : ℝ)-1 else 1) = (α j : ℝ)-1 := by
        simp
      rw [hi, hj]
      ring
    _ = _ := by
      unfold taylorBox
      rw [Finset.prod_univ_sum]

omit [Fintype ι] in
theorem pairFactor_tendsto (i j k : ι) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, pairFactor i j k n) atTop
      (𝓝 (pairLimit i j k)) := by
  by_cases hi : k = i <;> by_cases hj : k = j
  · have he : (fun M : ℕ => ∑ n ∈ Finset.range M, pairFactor i j k n) =
        (fun M : ℕ => ∑ n ∈ Finset.range M, ((n : ℝ)-1)^2*(coeff n)^2) := by
      funext M
      apply Finset.sum_congr rfl
      intro n _
      rw [pairFactor, if_pos hi, if_pos hj]
      ring
    rw [he]
    rw [pairLimit, if_pos hi, if_pos hj]
    exact centered_second_tendsto
  · have he : (fun M : ℕ => ∑ n ∈ Finset.range M, pairFactor i j k n) =
        (fun M : ℕ => ∑ n ∈ Finset.range M, ((n : ℝ)-1)*(coeff n)^2) := by
      funext M
      apply Finset.sum_congr rfl
      intro n _
      rw [pairFactor, if_pos hi, if_neg hj]
      ring
    rw [he]
    rw [pairLimit, if_pos hi, if_neg hj]
    exact centered_first_tendsto
  · have he : (fun M : ℕ => ∑ n ∈ Finset.range M, pairFactor i j k n) =
        (fun M : ℕ => ∑ n ∈ Finset.range M, ((n : ℝ)-1)*(coeff n)^2) := by
      funext M
      apply Finset.sum_congr rfl
      intro n _
      rw [pairFactor, if_neg hi, if_pos hj]
      ring
    rw [he]
    rw [pairLimit, if_neg hi, if_pos hj]
    exact centered_first_tendsto
  · rw [pairLimit, if_neg hi, if_neg hj]
    simpa only [pairFactor, if_neg hi, if_neg hj, mul_one] using mass1_tendsto

theorem pairMoment_tendsto (i j : ι) :
    Tendsto (fun M : ℕ => pairMoment i j M) atTop (𝓝 (if i = j then 2 else 0)) := by
  have ht := tendsto_finset_prod Finset.univ (fun k _ => pairFactor_tendsto i j k)
  have hprod : (∏ k : ι, pairLimit i j k) = if i = j then (2:ℝ) else 0 := by
    by_cases hij : i = j
    · subst j
      have he (k : ι) : pairLimit i i k = if k = i then 2 else 1 := by
        by_cases hk : k = i <;> simp [pairLimit, hk]
      simp_rw [he]
      simp
    · rw [if_neg hij]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pairLimit, hij])
  rw [hprod] at ht
  simpa only [pairMoment_eq_product] using ht

end Pairs

/-- Exact centered degree on the integer tensor grid, viewed in ℝ. -/
def centeredDegree (α : ι → ℕ) : ℝ := (totalDegree α : ℝ)-(Fintype.card ι : ℝ)

theorem centeredDegree_eq_sum (α : ι → ℕ) :
    centeredDegree α = ∑ i : ι, ((α i : ℝ)-1) := by
  simp [centeredDegree, totalDegree, Finset.sum_sub_distrib]

/-- Centered second moment of the actual finite tensor coefficients. -/
def centeredBoxMoment (M : ℕ) : ℝ :=
  ∑ α ∈ taylorBox ι M, (centeredDegree α)^2*(productCoeff α)^2

theorem centeredBoxMoment_eq_pairs (M : ℕ) :
    centeredBoxMoment (ι := ι) M = ∑ i : ι, ∑ j : ι, pairMoment i j M := by
  unfold centeredBoxMoment pairMoment
  calc
    _ = ∑ α ∈ taylorBox ι M, ∑ i : ι, ∑ j : ι,
        ((α i : ℝ)-1)*((α j : ℝ)-1)*(productCoeff α)^2 := by
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [centeredDegree_eq_sum, pow_two]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]

/-- The limiting centered tensor second moment is exactly 2d:
all off-diagonal centered products tend to zero. -/
theorem centeredBoxMoment_tendsto :
    Tendsto (fun M : ℕ => centeredBoxMoment (ι := ι) M) atTop
      (𝓝 (2*(Fintype.card ι : ℝ))) := by
  classical
  have ht := tendsto_finset_sum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    tendsto_finset_sum Finset.univ (fun j (_ : j ∈ (Finset.univ : Finset ι)) =>
      pairMoment_tendsto i j))
  have hs : (∑ i : ι, ∑ j : ι, if i = j then (2:ℝ) else 0) =
      2*(Fintype.card ι : ℝ) := by
    simp [mul_comm]
  rw [hs] at ht
  simpa only [centeredBoxMoment_eq_pairs] using ht

/-- The useful central layer cut: every good exponent is in the intended
finite Taylor box if its radius does not exceed h. -/
theorem good_in_box (d h : ℕ) (R : ℝ) (hRh : R ≤ (h:ℝ))
    (α : Fin d → ℕ) (ha : |(totalDegree α:ℝ)-(d:ℝ)| ≤ R) :
    α ∈ taylorBox (Fin d) (d+h+1) := by
  have hd := (le_abs_self ((totalDegree α:ℝ)-(d:ℝ))).trans (ha.trans hRh)
  have hdeg : totalDegree α ≤ d+h := by
    have hh : (totalDegree α:ℝ) ≤ (d:ℝ)+(h:ℝ) := by linarith
    exact_mod_cast hh
  rw [mem_taylorBox]
  intro i
  exact (coordinate_le_totalDegree α i).trans_lt (Nat.lt_succ_of_le hdeg)

def goodSet (d h : ℕ) (R : ℝ) : Finset (Fin d → ℕ) :=
  (taylorBox (Fin d) (d+h+1)).filter (fun α => |(totalDegree α:ℝ)-(d:ℝ)| ≤ R)

theorem goodSet_eq_large_box (d h M : ℕ) (R : ℝ) (hRh : R ≤ (h:ℝ))
    (hM : d+h+1 ≤ M) :
    (taylorBox (Fin d) M).filter (fun α => |(totalDegree α:ℝ)-(d:ℝ)| ≤ R) =
      goodSet d h R := by
  ext α
  simp only [goodSet, Finset.mem_filter]
  constructor
  · intro ha
    exact ⟨good_in_box d h R hRh α ha.2, ha.2⟩
  · intro ha
    exact ⟨taylorBox_mono hM ha.1, ha.2⟩

/-- Elementary pointwise Chebyshev estimate, including the good-set term. -/
theorem cheb_term (x p R : ℝ) (hp : 0 ≤ p) (hR : 0 < R) :
    p ≤ (if |x| ≤ R then p else 0) + (x^2*p)/R^2 := by
  by_cases hx : |x| ≤ R
  · rw [if_pos hx]
    have ht : 0 ≤ (x^2*p)/R^2 := by positivity
    linarith
  · rw [if_neg hx, zero_add]
    have hsq : R^2 ≤ x^2 := by
      have hh := pow_le_pow_left₀ hR.le (le_of_lt (lt_of_not_ge hx)) 2
      simpa only [sq_abs] using hh
    apply (le_div_iff₀ (by positivity : 0 < R^2)).2
    calc
      p * R^2 = R^2*p := mul_comm _ _
      _ ≤ x^2*p := mul_le_mul_of_nonneg_right hsq hp

/-- Chebyshev lower bound on the mass of the good set, obtained by taking
limits of exact finite-box second moments. -/
theorem goodMass_lower (d h : ℕ) (R : ℝ) (hR : 0 < R) (hRh : R ≤ (h:ℝ)) :
    1 - (2*(d:ℝ))/R^2 ≤ ∑ α ∈ goodSet d h R, (productCoeff α)^2 := by
  let G : ℝ := ∑ α ∈ goodSet d h R, (productCoeff α)^2
  have hm := tensor_mass_tendsto (ι := Fin d)
  have hv : Tendsto (fun M : ℕ => centeredBoxMoment (ι := Fin d) M) atTop
      (𝓝 (2*(d:ℝ))) := by
    simpa only [Fintype.card_fin] using centeredBoxMoment_tendsto (ι := Fin d)
  have ht := hm.sub (hv.div_const (R^2))
  apply le_of_tendsto_of_tendsto ht (tendsto_const_nhds (x := G))
  filter_upwards [eventually_ge_atTop (d+h+1)] with M hM
  have hsum :
      (∑ α ∈ taylorBox (Fin d) M, (productCoeff α)^2) ≤ G +
        (centeredBoxMoment (ι := Fin d) M)/R^2 := by
    calc
      _ ≤ ∑ α ∈ taylorBox (Fin d) M,
          ((if |(totalDegree α:ℝ)-(d:ℝ)| ≤ R then (productCoeff α)^2 else 0) +
            ((centeredDegree α)^2*(productCoeff α)^2)/R^2) := by
        apply Finset.sum_le_sum
        intro α _
        simpa only [centeredDegree, Fintype.card_fin] using
          cheb_term (centeredDegree α) ((productCoeff α)^2) R (sq_nonneg _) hR
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, goodSet_eq_large_box d h M R hRh hM]
        unfold centeredBoxMoment
        simp only [G, div_eq_mul_inv, Finset.sum_mul]
  change (∑ α ∈ taylorBox (Fin d) M, (productCoeff α)^2) -
    (centeredBoxMoment (ι := Fin d) M)/R^2 ≤ G
  linarith

/-- From the good central layer estimate to the Fejér weighted mass itself. -/
theorem bandMass_lower (d h : ℕ) (R : ℝ) (hR : 0 < R) (hRh : R ≤ (h:ℝ)) :
    (1 - R/((h:ℝ)+1))^2 * (1-(2*(d:ℝ))/R^2) ≤
      ∑ α ∈ taylorBox (Fin d) (d+h+1), (bandCoeff h d α)^2 := by
  let a : ℝ := 1 - R/((h:ℝ)+1)
  have hd : (0:ℝ) < (h:ℝ)+1 := by positivity
  have ha : 0 ≤ a := by
    have hh : R/((h:ℝ)+1) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
    dsimp [a]
    linarith
  calc
    _ ≤ a^2 * ∑ α ∈ goodSet d h R, (productCoeff α)^2 :=
      mul_le_mul_of_nonneg_left (goodMass_lower d h R hR hRh) (sq_nonneg a)
    _ = ∑ α ∈ goodSet d h R, a^2*(productCoeff α)^2 := Finset.mul_sum _ _ _
    _ ≤ ∑ α ∈ goodSet d h R, (bandCoeff h d α)^2 := by
      apply Finset.sum_le_sum
      intro α hα
      have hαgood := (Finset.mem_filter.mp hα).2
      let k : ℤ := ((totalDegree α : ℕ) : ℤ) - (d : ℤ)
      have hk : |(k:ℝ)| ≤ R := by
        simpa only [k, Int.cast_sub, Int.cast_natCast] using hαgood
      have hw : a ≤ fejerWeight h k := by
        unfold fejerWeight
        have hdiv := div_le_div_of_nonneg_right hk hd.le
        dsimp [a]
        exact le_trans (by linarith : 1-R/((h:ℝ)+1) ≤ 1-|(k:ℝ)|/((h:ℝ)+1))
          (le_max_left _ _)
      unfold bandCoeff
      change a^2*(productCoeff α)^2 ≤ (fejerWeight h k*productCoeff α)^2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hw 2) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)

end BHProgressions.BlaschkeMass
#print axioms BHProgressions.BlaschkeMass.mass1_tendsto
#print axioms BHProgressions.BlaschkeMass.centered_first_moment
#print axioms BHProgressions.BlaschkeMass.centered_second_moment
#print axioms BHProgressions.BlaschkeMass.centered_first_tendsto
#print axioms BHProgressions.BlaschkeMass.centered_second_tendsto
#print axioms BHProgressions.BlaschkeMass.tensor_mass_tendsto
#print axioms BHProgressions.BlaschkeMass.pairMoment_eq_product
#print axioms BHProgressions.BlaschkeMass.pairFactor_tendsto
#print axioms BHProgressions.BlaschkeMass.pairMoment_tendsto
#print axioms BHProgressions.BlaschkeMass.centeredDegree_eq_sum
#print axioms BHProgressions.BlaschkeMass.centeredBoxMoment_eq_pairs
#print axioms BHProgressions.BlaschkeMass.centeredBoxMoment_tendsto
#print axioms BHProgressions.BlaschkeMass.good_in_box
#print axioms BHProgressions.BlaschkeMass.goodSet_eq_large_box
#print axioms BHProgressions.BlaschkeMass.cheb_term
#print axioms BHProgressions.BlaschkeMass.goodMass_lower
#print axioms BHProgressions.BlaschkeMass.bandMass_lower
end
