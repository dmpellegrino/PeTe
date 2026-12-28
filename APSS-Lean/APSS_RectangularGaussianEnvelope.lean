import APSS_RectangularRounding
import APSS_GaussianFixedMeans

open MeasureTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Equal-scale Gaussian envelope when the entropy is at most 7 N².
No independence of the members of the family is needed. -/
theorem rectangle_gaussian_family_envelope {d M : ℕ} [Nonempty (Fin M)] (hd : 0 < d)
    {N : ℝ} (hN : 1 ≤ N) (hcard : (M:ℝ)+1 ≤ Real.exp (7*N^2))
    (F : Fin M → GSpace d → ℝ) (f : Fin M → ℝ)
    (hmean : ∀ j, (∫ z, F j z ∂stdGaussianE d) ≤ f j)
    (hlip : ∀ j, LipschitzWith ⟨2/N^2,by positivity⟩ (F j)) :
    ∃ R : GSpace d → ℝ, Integrable R (stdGaussianE d) ∧ (∀ z, 0 ≤ R z) ∧
      (∫ z, R z ∂stdGaussianE d) ≤ 18/N ∧ ∀ j z, F j z ≤ f j+R z := by
  have hN0 : 0 < N := by linarith
  let L : Fin M → ℝ≥0 := fun _ => ⟨2/N^2,by positivity⟩
  have H := ranked_gaussian_maximum hd F L (fun _ => by change 0 < (2/N^2 : ℝ); positivity) hlip
    (K := 6/N) (by positivity) (fun j => by
      have hr : (j.val:ℝ)+2 ≤ (M:ℝ)+1 := by
        have hj : j.val+1 ≤ M := Nat.succ_le_of_lt j.isLt
        exact_mod_cast (show j.val+2 ≤ M+1 by omega)
      have H := Real.log_le_log (by positivity : 0 < (j.val:ℝ)+2) (hr.trans hcard)
      rw [Real.log_exp] at H
      dsimp [L]
      have h := mul_le_mul_of_nonneg_left H (sq_nonneg (2/N^2))
      unfold rankLog
      calc
        _ ≤ (2/N^2)^2*(7*N^2) := h
        _ ≤ (6/N)^2 := by field_simp; nlinarith)
  refine ⟨positiveMaximum F,H.1,?_,?_,?_⟩
  · intro z
    rw [positiveMaximum,Finset.sup'_apply]
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin M))
    exact (le_max_right (centered (F j) z) 0).trans
      (Finset.le_sup' (fun i => max (centered (F i) z) 0) (Finset.mem_univ j))
  · convert H.2 using 1 <;> ring
  · intro j z
    have h := (le_max_left (centered (F j) z) 0).trans
      (Finset.le_sup' (fun i => max (centered (F i) z) 0) (Finset.mem_univ j))
    have h' : centered (F j) z ≤ positiveMaximum F z := by
      rwa [positiveMaximum,Finset.sup'_apply]
    unfold centered at h'
    linarith [hmean j]

/-- The deterministic numerical part of the rectangular entropy estimate. -/
theorem rectangle_entropy {N : ℝ} (hN : 1 ≤ N) :
    Real.log 2 + N*Real.log (1+8*N^2) ≤ 7*N^2 := by
  have hN0 : 0 < N := by linarith
  have h1 : 1+8*N^2 ≤ (1+3*N)^2 := by nlinarith
  have H := Real.log_le_log (by positivity : 0 < 1+8*N^2) h1
  rw [Real.log_pow] at H
  norm_num at H
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1+3*N by positivity)
  have h3 : Real.log (1+8*N^2) ≤ 6*N := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hN0.le
  have h5 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  nlinarith

/-- Row masking expresses a rectangular output as a full output. -/
def rectangleRowMask {m n : ℕ} (I : Finset (Fin m)) (C : Fin m → Fin n → ℝ) :
    Fin m → Fin n → ℝ := fun i j => if i ∈ I then C i j else 0

theorem rectangle_gaussian_mask_output {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (x : Fin n → ℝ) {b : ℝ} (hb : 0 < b) (z : GSpace (m*n)) :
    rectangleOutput b (gaussianMatrix C z) I x =
    (∑ i, |∑ j, rectangleRowMask I C i j*x j*z (finProdFinEquiv (i,j))|^b)^(1/b) := by
  unfold rectangleOutput
  congr 1
  classical
  symm
  calc
    _ = ∑ i ∈ I, |∑ j, rectangleRowMask I C i j*x j*z (finProdFinEquiv (i,j))|^b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro i _ hi
      simp [rectangleRowMask,hi,Real.zero_rpow hb.ne']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [rectangleRowMask,hi,gaussianMatrix,mul_right_comm]

theorem rectangle_gaussian_fixed_mean {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (x : Fin n → ℝ) {b : ℝ} (hb : 1 ≤ b) :
    Integrable (fun z => rectangleOutput b (gaussianMatrix C z) I x) (stdGaussianE (m*n)) ∧
    (∫ z, rectangleOutput b (gaussianMatrix C z) I x ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor b * rectangleSquareOutput b C I x := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hi,he⟩ := gaussian_fixed_output_mean (rectangleRowMask I C) x finProdFinEquiv
    finProdFinEquiv.injective hb
  have hmask : (∑ i, (rowSquare (rectangleRowMask I C) x i)^b) =
      ∑ i ∈ I, (rowSquare C x i)^b := by
    classical
    have H : (∑ i, (rowSquare (rectangleRowMask I C) x i)^b) =
        ∑ i ∈ I, (rowSquare (rectangleRowMask I C) x i)^b := by
      symm
      apply Finset.sum_subset (Finset.subset_univ I)
      intro i _ hi
      simp [rowSquare,rectangleRowMask,hi,Real.zero_rpow hb0.ne']
    rw [H]
    apply Finset.sum_congr rfl
    intro i hi
    simp [rowSquare,rectangleRowMask,hi]
  simp_rw [← rectangle_gaussian_mask_output C I x hb0] at hi he
  rw [hmask] at he
  exact ⟨hi,by simpa [rectangleSquareOutput,gaussianMomentFactor,mul_comm] using he⟩

/-- Unit dual ball, including the endpoint b = 1. -/
def rectangleDualBall (m : ℕ) (b : ℝ) :=
  {y : Fin m → ℝ // if b = 1 then ∀ i, |y i| ≤ 1
     else ∑ i, |y i|^(b/(b-1)) ≤ 1}

theorem rectangleDualBall_nonempty (m : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    Nonempty (rectangleDualBall m b) := by
  refine ⟨⟨0,?_⟩⟩
  by_cases h : b = 1
  · simp [h]
  · have hq : 0 < b/(b-1) := by positivity
    simp [h,Real.zero_rpow hq.ne']

/-- The exact duality used to express the norm as a Gaussian linear-test supremum. -/
theorem rectangleDualBall_le {m : ℕ} {b : ℝ} (hb : 1 ≤ b) (v : Fin m → ℝ)
    (y : rectangleDualBall m b) : |∑ i, v i*y.val i| ≤ (∑ i, |v i|^b)^(1/b) := by
  by_cases h : b = 1
  · subst b
    simp only [one_div,inv_one,Real.rpow_one]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [rectangleDualBall] using (show ∀ i, |y.val i| ≤ 1 by simpa using y.property) i))
  · have hb' : 1 < b := lt_of_le_of_ne hb (Ne.symm h)
    have hbc : b.HolderConjugate (b/(b-1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hb').2 rfl
    have hy : ∑ i, |y.val i|^(b/(b-1)) ≤ 1 := by simpa [h] using y.property
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |v i|) (fun i => |y.val i|) hbc
    simp only [abs_abs] at H
    exact H.trans
      (mul_le_of_le_one_right (by positivity) (by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow
          (by positivity : 0 ≤ ∑ i, |y.val i|^(b/(b-1))) hy
          (by positivity : 0 ≤ 1/(b/(b-1)))))

theorem rectangleDualBall_attains {m : ℕ} {b : ℝ} (hb : 1 ≤ b) (v : Fin m → ℝ) :
    ∃ y : rectangleDualBall m b, ∑ i, v i*y.val i = (∑ i, |v i|^b)^(1/b) := by
  classical
  by_cases h : b = 1
  · subst b
    let y : Fin m → ℝ := fun i => if 0 ≤ v i then 1 else -1
    have hy : ∀ i, |y i| ≤ 1 := by
      intro i
      by_cases hi : 0 ≤ v i <;> simp [y,hi]
    refine ⟨⟨y,by simpa using hy⟩,?_⟩
    simp only [one_div,inv_one,Real.rpow_one]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ v i
    · simp [y,hi,abs_of_nonneg hi]
    · simp [y,hi,abs_of_neg (lt_of_not_ge hi)]
  · have hb' : 1 < b := lt_of_le_of_ne hb (Ne.symm h)
    have hbc : b.HolderConjugate (b/(b-1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hb').2 rfl
    obtain ⟨y,hy,he⟩ := finite_power_dual_attains v hbc
    exact ⟨⟨y,by simpa [h] using hy⟩,he⟩

/-- Lipschitz constant follows from precisely the weak squared variance of the
row-masked matrix for the fixed vector. -/
theorem rectangle_gaussian_lipschitz {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (x : Fin n → ℝ) {b : ℝ} (hb : 1 ≤ b)
    (σ : ℝ≥0)
    (henergy : ∀ y : rectangleDualBall m b,
      (∑ i ∈ I, ∑ j, (C i j)^2*(x j)^2*(y.val i)^2) ≤ (σ:ℝ)^2) :
    LipschitzWith σ (fun z => rectangleOutput b (gaussianMatrix C z) I x) := by
  letI := rectangleDualBall_nonempty m hb
  let B := rectangleRowMask I C
  let f := gaussianTruncatedSup B (fun _ : rectangleDualBall m b => x) Subtype.val
  have hE (y : rectangleDualBall m b) :
      ∑ i, ∑ j, (B i j)^2*(x j)^2*(y.val i)^2 ≤ (σ:ℝ)^2 := by
    have H : (∑ i, ∑ j, (B i j)^2*(x j)^2*(y.val i)^2) =
      ∑ i ∈ I, ∑ j, (C i j)^2*(x j)^2*(y.val i)^2 := by
      calc
        _ = ∑ i ∈ I, ∑ j, (B i j)^2*(x j)^2*(y.val i)^2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ I)
          intro i _ hi
          simp [B,rectangleRowMask,hi]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [B,rectangleRowMask,hi]
    rw [H]
    exact henergy y
  have hlip : LipschitzWith σ f := gaussianTruncatedSup_lipschitz_of_energy B _ _ σ hE
  have he (z : GSpace (m*n)) : f z = rectangleOutput b (gaussianMatrix C z) I x := by
    let v : Fin m → ℝ := fun i => ∑ j, B i j*x j*z (finProdFinEquiv (i,j))
    rw [rectangle_gaussian_mask_output C I x (by linarith) z]
    change f z = (∑ i, |v i|^b)^(1/b)
    have hh (y : rectangleDualBall m b) :
        (∑ ij : Fin m × Fin n, B ij.1 ij.2*x ij.2*y.val ij.1*z (finProdFinEquiv ij)) =
        ∑ i, v i*y.val i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    dsimp [f,gaussianTruncatedSup]
    simp_rw [hh]
    apply le_antisymm
    · exact ciSup_le (rectangleDualBall_le hb v)
    · obtain ⟨y,hy⟩ := rectangleDualBall_attains hb v
      rw [← hy,←abs_of_nonneg (show 0 ≤ ∑ i, v i*y.val i by rw [hy]; positivity)]
      exact le_ciSup ⟨_,Set.forall_mem_range.mpr (rectangleDualBall_le hb v)⟩ y
  rw [show (fun z => rectangleOutput b (gaussianMatrix C z) I x) = f from funext (fun z => (he z).symm)]
  exact hlip

/-- A finite grid of power-ball vectors with the manuscript's entropy bound,
containing all mesh vectors supported on J. N may be a real number. -/
theorem rectangle_finite_mesh {n : ℕ} (J : Finset (Fin n)) {N a : ℝ}
    (hN : 1 ≤ N) (hcard : (J.card:ℝ) ≤ N) (ha : 1 ≤ a) :
    ∃ M : ℕ, 0 < M ∧ (M:ℝ)+1 ≤ Real.exp (7*N^2) ∧
      ∃ u : Fin M → Fin n → ℝ, (∀ i, ∑ j, |u i j|^a ≤ 1) ∧
      (∀ i j, j ∉ J → u i j = 0) ∧
      ∀ k : Fin n → ℤ, (∀ j ∉ J, k j = 0) →
        (∑ j, |(k j:ℝ)/(4*N^2)|^a) ≤ 1 →
        ∃ i, u i = fun j => (k j:ℝ)/(4*N^2) := by
  classical
  let D := ⌊4*N^2⌋₊
  let U := (↥J) → Fin (2*D+1)
  let M := Fintype.card U
  let e : U ≃ Fin M := Fintype.equivFin U
  have hM : M = (2*D+1)^J.card := by simp [M,U,Fintype.card_fun]
  have hM0 : 0 < M := by rw [hM]; positivity
  have hD : (D:ℝ) ≤ 4*N^2 := Nat.floor_le (by positivity)
  have hN0 : 0 < N := by linarith
  have ha0 : 0 < a := by linarith
  have hB : 0 < 4*N^2 := by positivity
  let raw : U → Fin n → ℝ := fun v j =>
    if hj : j ∈ J then (((v ⟨j,hj⟩).val:ℝ)-D)/(4*N^2) else 0
  let u : Fin M → Fin n → ℝ := fun i =>
    if (∑ j, |raw (e.symm i) j|^a) ≤ 1 then raw (e.symm i) else 0
  refine ⟨M,hM0,?_,u,?_,?_,?_⟩
  · apply Real.le_exp_of_log_le
    have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM0
    have he : (M:ℝ)+1 ≤ 2*(1+8*N^2)^N := by
      calc
        _ ≤ 2*(M:ℝ) := by linarith
        _ ≤ 2*(1+8*N^2)^(J.card:ℝ) := by
          rw [hM,Nat.cast_pow,Real.rpow_natCast]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ 1+8*N^2) hcard) (by norm_num)
    refine (Real.log_le_log (by positivity) he).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow (by positivity)]
    exact rectangle_entropy hN
  · intro i
    by_cases h : (∑ j, |raw (e.symm i) j|^a) ≤ 1
    · simpa [u,h] using h
    · simp [u,h,Real.zero_rpow ha0.ne']
  · intro i j hj
    by_cases h : (∑ j, |raw (e.symm i) j|^a) ≤ 1 <;> simp [u,h,raw,hj]
  · intro k hks hkball
    have hk (j : Fin n) : |(k j:ℝ)| ≤ 4*N^2 := by
      have H := matrixTest_abs_le_one ha0 (⟨fun j => (k j:ℝ)/(4*N^2),hkball⟩ : MatrixTestBall n a) j
      change |(k j:ℝ)/(4*N^2)| ≤ 1 at H
      rw [abs_div,abs_of_pos hB] at H
      exact (div_le_iff₀ hB).mp H |>.trans_eq (one_mul _)
    have hkD (j : Fin n) : -(D:ℤ) ≤ k j ∧ k j ≤ (D:ℤ) := by
      have ha' : ((k j).natAbs:ℝ) ≤ 4*N^2 := by
        rcases Int.natAbs_eq (k j) with hh | hh
        · have H : (k j:ℝ) = ((k j).natAbs:ℝ) := by have H' := congrArg (fun z : ℤ => (z:ℝ)) hh; simpa only [Int.cast_natCast,Int.cast_neg] using H'
          have H' := hk j
          rw [H] at H'
          simpa only [abs_neg,abs_of_nonneg (show 0 ≤ ((k j).natAbs:ℝ) by positivity)] using H'
        · have H : (k j:ℝ) = -((k j).natAbs:ℝ) := by have H' := congrArg (fun z : ℤ => (z:ℝ)) hh; simpa only [Int.cast_natCast,Int.cast_neg] using H'
          have H' := hk j
          rw [H] at H'
          simpa only [abs_neg,abs_of_nonneg (show 0 ≤ ((k j).natAbs:ℝ) by positivity)] using H'
      have H : (k j).natAbs ≤ D := Nat.le_floor ha'
      have H' : ((k j).natAbs:ℤ) ≤ (D:ℤ) := by exact_mod_cast H
      rcases Int.natAbs_eq (k j) with hh | hh <;> omega
    let v : U := fun j => ⟨(k j.val+(D:ℤ)).toNat,by
      obtain ⟨hl,hu⟩ := hkD j.val
      omega⟩
    have hv : raw v = fun j => (k j:ℝ)/(4*N^2) := by
      funext j
      by_cases hj : j∈J
      · have H : 0 ≤ k j+(D:ℤ) := by have hh := (hkD j).1; omega
        have hh : ((k j+(D:ℤ)).toNat:ℝ) = (k j:ℝ)+D := by
          exact_mod_cast Int.toNat_of_nonneg H
        simp [raw,hj,v,hh]
      · simp [raw,hj,hks j hj]
    refine ⟨e v,?_⟩
    simp only [u,Equiv.symm_apply_apply,hv,if_pos hkball]

/-- Local Gaussian estimate in the rectangle lemma, without any stochastic
hypotheses. The only local assumption is the stated weak variance bound. -/
theorem rectangle_gaussian_local {m n : ℕ} (hd : 0 < m*n)
    (C : Fin m → Fin n → ℝ) (I : Finset (Fin m)) (J : Finset (Fin n))
    {N a b : ℝ} (hN : 1 ≤ N) (hcard : (J.card:ℝ) ≤ N)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsupp : ∀ i ∈ I, ∀ j ∉ J, C i j = 0)
    (henergy : ∀ x : Fin n → ℝ, (∑ j, |x j|^a ≤ 1) → ∀ y : rectangleDualBall m b,
       (∑ i ∈ I, ∑ j, (C i j)^2*(x j)^2*(y.val i)^2) ≤ (2/N^2)^2) :
    ∃ R : GSpace (m*n) → ℝ, Integrable R (stdGaussianE (m*n)) ∧ (∀ z, 0 ≤ R z) ∧
      (∫ z, R z ∂stdGaussianE (m*n)) ≤ 18/N ∧
      ∀ z (x : Fin n → ℝ), (∑ j, |x j|^a ≤ 1) →
        rectangleOutput b (gaussianMatrix C z) I x ≤
        gaussianMomentFactor b*rectangleSquareOutput b C I x + R z +
          matrixOperator a b (gaussianMatrix C z)/(4*N) := by
  obtain ⟨M,hM0,hMc,u,hu,hus,hcover⟩ := rectangle_finite_mesh J hN hcard ha
  letI : Nonempty (Fin M) := ⟨⟨0,hM0⟩⟩
  let F : Fin M → GSpace (m*n) → ℝ := fun i z => rectangleOutput b (gaussianMatrix C z) I (u i)
  let f := fun i => gaussianMomentFactor b*rectangleSquareOutput b C I (u i)
  obtain ⟨R,hRi,hRn,hRe,hR⟩ := rectangle_gaussian_family_envelope hd hN hMc F f
    (fun i => (rectangle_gaussian_fixed_mean C I (u i) hb).2)
    (fun i => rectangle_gaussian_lipschitz C I (u i) hb ⟨2/N^2,by positivity⟩ (henergy (u i) (hu i)))
  refine ⟨R,hRi,hRn,hRe,?_⟩
  intro z x hx
  apply rectangle_local_from_mesh (gaussianMatrix C z) C I J (by linarith) hcard ha hb
    (gaussianMomentFactor_nonneg b) (fun i hi j hj => by simp [gaussianMatrix,hsupp i hi j hj]) _ x hx
  intro k hks hkb
  obtain ⟨i,hi⟩ := hcover k hks hkb
  simpa [F,f,hi] using hR i z

/-- V68 rectangular lemma, for all finite a,b ≥ 1, with absolute constant 72.
The variance hypothesis is precisely the square of the bound ρₖ ≤ 2/Nₖ². -/
theorem gaussian_rectangular_bound {ι : Type*} {m n : ℕ} (hd : 0 < m*n)
    (S : Finset ι) (I : ι → Finset (Fin m)) (J : ι → Finset (Fin n))
    (hI : Set.PairwiseDisjoint (↑S) I)
    (C : Fin m → Fin n → ℝ)
    (hC : ∀ i j, (∀ k ∈ S, i ∉ I k) → C i j = 0)
    (hsupp : ∀ k ∈ S, ∀ i ∈ I k, ∀ j ∉ J k, C i j = 0)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (N : ι → ℝ) (hN : ∀ k ∈ S, 1 ≤ N k)
    (hcard : ∀ k ∈ S, ((J k).card:ℝ) ≤ N k)
    (hs : ∑ k ∈ S, (N k)⁻¹ ≤ 2)
    (henergy : ∀ k ∈ S, ∀ x : Fin n → ℝ, (∑ j, |x j|^a ≤ 1) → ∀ y : rectangleDualBall m b,
      (∑ i ∈ I k, ∑ j, (C i j)^2*(x j)^2*(y.val i)^2) ≤ (2/(N k)^2)^2) :
    Integrable (fun z => matrixOperator a b (gaussianMatrix C z)) (stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator a b (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤
      2*gaussianMomentFactor b*gridSquareFunctionSup a b C+72 := by
  classical
  have H (k : ι) (hk : k ∈ S) :=
    rectangle_gaussian_local hd C (I k) (J k) (hN k hk) (hcard k hk) ha hb (hsupp k hk) (henergy k hk)
  choose R hRi hRn hRe hR using H
  let Q (k : ι) : GSpace (m*n) → ℝ := if hk : k∈S then R k hk else 0
  have H' := gaussian_rectangular_assembly S I hI C hC (show 0 < a by linarith) hb
    (gaussianMomentFactor_nonneg b) (C0 := 18) (by norm_num) N
    (fun k hk => lt_of_lt_of_le zero_lt_one (hN k hk)) hs Q
    (fun k hk => by simpa [Q,hk] using hRi k hk)
    (fun k hk => by simpa [Q,hk] using hRn k hk)
    (fun k hk => by simpa [Q,hk,div_eq_mul_inv] using hRe k hk)
    (fun z x hx k hk => by simpa [Q,hk] using hR k hk z x hx)
  convert H' using 1 <;> norm_num

#print axioms rectangle_gaussian_family_envelope
#print axioms rectangle_entropy
#print axioms rectangle_gaussian_mask_output
#print axioms rectangle_gaussian_fixed_mean
#print axioms rectangleDualBall_nonempty
#print axioms rectangleDualBall_le
#print axioms rectangleDualBall_attains
#print axioms rectangle_gaussian_lipschitz
#print axioms rectangle_finite_mesh
#print axioms rectangle_gaussian_local
#print axioms gaussian_rectangular_bound
end
end APSS
