import APSS_GaussianMomentBound

open MeasureTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- A fixed absolute counting coefficient works on every dyadic band. -/
theorem band_count_coefficient {L t : ℝ} (hL : 3/2 ≤ L) (ht : 2 ≤ t) (j : ℕ) :
    Real.log 5 + 8*t*bandScale L j ≤ 20*t*bandScale L j := by
  have hL0 : 0 < L := by linarith
  have hlog : (1/3:ℝ) ≤ Real.log L := by
    have H := Real.log_le_sub_one_of_pos (by positivity : 0 < L⁻¹)
    rw [Real.log_inv] at H
    have hinv : L⁻¹ ≤ 2/3 := by
      rw [← one_div]
      exact (div_le_iff₀ hL0).mpr (by linarith)
    linarith
  have hpow : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have hu : 1/6 ≤ bandScale L j := by
    unfold bandScale
    nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ Real.log L by linarith)]
  have htu : (1/3:ℝ) ≤ t*bandScale L j := by
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ bandScale L j by linarith)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

/-- A numerical simplification of the certified band estimate. -/
theorem gaussian_band_numerical_bound {t θ u γ : ℝ} (ht : 2 ≤ t) (hθ : 0 < θ) (hu : 0 ≤ u)
    (hγ : γ ≤ 2*Real.sqrt t) :
    γ+3*Real.sqrt (1+(20*t*u+1)*Real.exp (-θ*u)) ≤
      15*Real.sqrt t*(1+Real.sqrt u*Real.exp (-θ*u/2)) := by
  let d := Real.sqrt u*Real.exp (-θ*u/2)
  let r := Real.sqrt t
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = t := Real.sq_sqrt (by linarith)
  have hr1 : 1 ≤ r := by
    have H := Real.sqrt_le_sqrt (show (1:ℝ) ≤ t by linarith)
    simpa [r] using H
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd2 : d^2 = u*Real.exp (-θ*u) := by
    dsimp [d]
    rw [mul_pow,Real.sq_sqrt hu,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hexp : Real.exp (-θ*u) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (show -θ*u ≤ 0 by nlinarith)
  have hsq : 1+(20*t*u+1)*Real.exp (-θ*u) ≤ (2+5*r*d)^2 := by
    have he : (20*t*u+1)*Real.exp (-θ*u) = 20*r^2*d^2+Real.exp (-θ*u) := by
      rw [hr2,hd2]
      ring
    rw [he]
    nlinarith [mul_nonneg hr hd, sq_nonneg (r*d)]
  have H := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2+5*r*d)] at H
  change γ+3*Real.sqrt (1+(20*t*u+1)*Real.exp (-θ*u)) ≤ 15*r*(1+d)
  change γ ≤ 2*r at hγ
  nlinarith

/-- The last exponent simplification in a form suited to the summed bound. -/
theorem band_prefactor_bound {t q θ : ℝ} (ht : 0 < t) (hq : 1 ≤ q)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (he : θ = 1-q/2) :
    Real.sqrt t*(t/θ)^(1/q)/Real.sqrt θ ≤
      Real.exp 1*t^(1/2+1/q)/θ := by
  rw [Real.sqrt_eq_rpow,Real.div_rpow ht.le hθ.le,Real.sqrt_eq_rpow]
  have H := theta_power_bound hθ hθ1 hq he
  have h1 : t^((1:ℝ)/2)* (t^(1/q)/θ^(1/q))/θ^((1:ℝ)/2) =
      t^(1/2+1/q)*θ^(-1/2-1/q) := by
    rw [Real.rpow_add ht,show -1/2-1/q = -(1/2+1/q) by ring,
      Real.rpow_neg hθ.le,Real.rpow_add hθ]
    field_simp
  calc
    _ = t^(1/2+1/q)*θ^(-1/2-1/q) := h1
    _ ≤ t^(1/2+1/q)*(Real.exp 1/θ) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

/-- Application of the concrete Gaussian band estimate to every mask of a
normalized matrix. Only the deterministic normalization of the original
matrix is assumed. -/
theorem normalized_band_mask_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hrows : ∀ i, ∑ j, |A i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |A i j|^q ≤ 1)
    (hweak : ∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (hD1 : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1)
    (hD2 : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1)
    (j : ℕ) :
    let t := p/(p-1)
    let θ := 1-q/2
    let u := bandScale L j
    let B := bandMatrix A u
    let G := fun w => matrixOperator p q (gaussianMatrix B w)
    Integrable G (stdGaussianE (m*n)) ∧
      (∫ w, G w ∂stdGaussianE (m*n)) ≤
        720*Real.sqrt t*(t/θ)^(1/q)*(1+Real.sqrt u*Real.exp (-θ*u/2)) := by
  intro t θ u B G
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨_,_,_,_,ht⟩ := mass_conjugate_parameters hpt hqv hpq hq2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hu : 0 < u := bandScale_pos (by linarith) j
  have hAB (i : Fin m) (j : Fin n) : |B i j| ≤ |A i j| := bandScalar_abs_le u (A i j)
  have hs : 0 < 2*q/(2-q) := div_pos (by positivity) (by linarith)
  obtain ⟨hi,he⟩ := gaussian_band_normalized hm hn B hp hpq hq2 hu
    (by linarith : 0 < L) hsize
    (fun i j => bandScalar_abs_lower u (A i j)) (fun i j => bandScalar_abs_cap u (A i j))
    (fun i => (entry_power_sum_mono hpt.right_pos.le _ _ (hAB i)).trans (hrows i))
    (fun j => (entry_power_sum_mono hq0.le _ _ (fun i => hAB i j)).trans (hcols j))
    (band_count_coefficient hL ht.le j)
    (fun j => (column_norm_mono_entries A B hAB hs j).trans (hweak j))
    (fun x hx => (rowSquare_power_sum_mono A B hAB x hq0.le).trans (hD1 x hx))
    (fun y hy => (rowSquare_power_sum_mono (fun j i => A i j) (fun j i => B i j)
      (fun j i => hAB i j) y hpt.right_pos.le).trans (hD2 y hy))
  have hγ : max (gaussianMomentFactor q) (gaussianMomentFactor t) ≤ 2*Real.sqrt t := by
    apply max_le
    · exact (gaussianMomentFactor_le_two_sqrt hq.le).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
    · exact gaussianMomentFactor_le_two_sqrt (by linarith)
  have hn := gaussian_band_numerical_bound ht.le hθ hu.le hγ
  refine ⟨hi,he.trans ?_⟩
  calc
    _ ≤ 48*(t/θ)^(1/q)*(15*Real.sqrt t*(1+Real.sqrt u*Real.exp (-θ*u/2))) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- All dyadic bands together have the uniform dependence of the desired
lemma, with an explicit absolute constant. No residual/grid estimate is used. -/
theorem normalized_band_sum_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hrows : ∀ i, ∑ j, |A i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |A i j|^q ≤ 1)
    (hweak : ∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (hD1 : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1)
    (hD2 : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1)
    (J : ℕ) (hJ : (J:ℝ) ≤ 16/Real.sqrt (1-q/2)) :
    let t := p/(p-1)
    let θ := 1-q/2
    let G := fun j w => matrixOperator p q (gaussianMatrix (bandMatrix A (bandScale L j)) w)
    (∀ j, Integrable (G j) (stdGaussianE (m*n))) ∧
      ∑ j ∈ Finset.range J, (∫ w, G j w ∂stdGaussianE (m*n)) ≤
        23040 * Real.exp 1 * t^(1/2+1/q)/θ := by
  intro t θ G
  have hq : 1 < q := hp.trans_le hpq
  have ht : 0 < t := by dsimp [t]; positivity
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  let K := 720*Real.sqrt t*(t/θ)^(1/q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H (j : ℕ) := normalized_band_mask_bound hm hn A hp hpq hq2 hL hsize
    hrows hcols hweak hD1 hD2 j
  refine ⟨fun j => (H j).1,?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.range J, K*(1+Real.sqrt (bandScale L j)*Real.exp (-θ*bandScale L j/2)) :=
      Finset.sum_le_sum fun j _ => (H j).2
    _ = K*((J:ℝ)+∑ j ∈ Finset.range J, Real.sqrt (bandScale L j)*Real.exp (-θ*bandScale L j/2)) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp
    _ ≤ K*(16/Real.sqrt θ+16/Real.sqrt θ) := mul_le_mul_of_nonneg_left
      (add_le_add hJ (bandScale_decay_sum (by linarith) hθ J)) hK
    _ = 23040*(Real.sqrt t*(t/θ)^(1/q)/Real.sqrt θ) := by dsimp [K]; ring
    _ ≤ _ := by
      have H' := mul_le_mul_of_nonneg_left (band_prefactor_bound ht hq.le hθ hθ1 rfl)
        (by norm_num : (0:ℝ) ≤ 23040)
      calc
        _ ≤ 23040*(Real.exp 1*t^(1/2+1/q)/θ) := H'
        _ = _ := by ring

/-- The large-entry cutoff follows from the weak column normalization. -/
theorem weak_column_entry_bound {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hweak : ∀ j, (∑ i, |A i j|^s)^(1/s) ≤ Real.sqrt (1/L))
    (i : Fin m) (j : Fin n) : |A i j| ≤ Real.exp (-bandScale L 0) := by
  have H : |A i j|^s ≤ ∑ k, |A k j|^s :=
    Finset.single_le_sum (f := fun k : Fin m => |A k j|^s) (fun k _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) H
    (div_nonneg zero_le_one hs.le)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div, div_self hs.ne', Real.rpow_one] at H'
  refine H'.trans ((hweak j).trans ?_)
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hL.le]
  rw [Real.rpow_def_of_pos hL]
  congr 1
  simp [bandScale]
  ring_nf <;> exact le_rfl

/-- Conditional reduction of the uniform Gaussian estimate to the grid bound
for matrices with small Euclidean column norms. All other hypotheses are
deterministic normalizations of the original matrix. -/
theorem gaussian_uniform_normalized_reduction {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L K : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hrows : ∀ i, ∑ j, |A i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |A i j|^q ≤ 1)
    (hweak : ∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (hD1 : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1)
    (hD2 : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1)
    (hgrid : ∀ B : Fin m → Fin n → ℝ,
      (∀ j, Real.sqrt (∑ i, (B i j)^2) ≤ L^(-2:ℝ)) →
      (∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare B x i)^q ≤ 1) →
      (∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
        ∑ j, (rowSquare (fun j i => B i j) y j)^(p/(p-1)) ≤ 1) →
      Integrable (fun w => matrixOperator p q (gaussianMatrix B w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix B w) ∂stdGaussianE (m*n)) ≤ K*Real.sqrt (p/(p-1))) :
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        K*Real.sqrt (p/(p-1)) + 23040*Real.exp 1*(p/(p-1))^(1/2+1/q)/(1-q/2) := by
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hθ : 0 < 1-q/2 := by linarith
  have hθ1 : 1-q/2 ≤ 1 := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨J,hJ,hJ'⟩ := exists_dyadic_cutoff hθ hθ1
  let R := smallMatrix A (bandScale L J)
  have hRA (i : Fin m) (j : Fin n) : |R i j| ≤ |A i j| := smallScalar_abs_le _ _
  have ht : 0 ≤ p/(p-1) := by positivity
  obtain ⟨hRi,hRe⟩ := hgrid R
    (smallMatrix_column_energy A hq0 hq2 (by linarith) hcols J hJ)
    (fun x hx => (rowSquare_power_sum_mono A R hRA x hq0.le).trans (hD1 x hx))
    (fun y hy => (rowSquare_power_sum_mono (fun j i => A i j) (fun j i => R i j)
      (fun j i => hRA i j) y ht).trans (hD2 y hy))
  obtain ⟨hBi,hBe⟩ := normalized_band_sum_bound hm hn A hp hpq hq2 hL hsize
    hrows hcols hweak hD1 hD2 J hJ'
  have hs : 0 < 2*q/(2-q) := div_pos (by positivity) (by linarith)
  have hpart := dyadic_matrix_partition A (by linarith : 1 < L)
    (weak_column_entry_bound A hs (by linarith) hweak) J
  obtain ⟨hi,he⟩ := gaussian_operator_integral_partition (Finset.range J) A R
    (fun j => bandMatrix A (bandScale L j)) hpart (by linarith : 0 < p) hqv hRi (fun j _ => hBi j)
  exact ⟨hi, he.trans (add_le_add hRe hBe)⟩

#print axioms band_count_coefficient
#print axioms gaussian_band_numerical_bound
#print axioms band_prefactor_bound
#print axioms normalized_band_mask_bound
#print axioms normalized_band_sum_bound
#print axioms weak_column_entry_bound
#print axioms gaussian_uniform_normalized_reduction
end
end APSS
