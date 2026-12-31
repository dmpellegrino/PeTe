import CyclicBH_V09
import Mathlib.Algebra.Polynomial.Roots

/-! Bernstein coefficient ingredients for Lemma 3.5 of Pellegrino--Raposo.
The alternation values are obtained directly from the binomial theorem. -/
namespace CyclicBH
open Finset Polynomial

noncomputable def bernsteinAlternant (d : ℕ) (m : ℕ) : ℂ :=
  (-1)^(d-m) * (Nat.choose (2*d) (2*m) : ℂ)

private lemma even_term_re (d m : ℕ) (hm : m ≤ d) (a b : ℝ) :
    (((a:ℂ)^(2*m)) * ((b:ℂ)*Complex.I)^(2*d-2*m) *
      (Nat.choose (2*d) (2*m):ℂ)).re =
      ((-1:ℝ)^(d-m)) * (Nat.choose (2*d) (2*m):ℝ) *
        (a^2)^m * (b^2)^(d-m) := by
  rw [show 2*d-2*m = 2*(d-m) by omega, mul_pow, pow_mul Complex.I 2,
    Complex.I_sq, pow_mul (a:ℂ) 2 m, pow_mul (b:ℂ) 2 (d-m)]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_natCast, Complex.ofReal_re]
  ring

private lemma odd_term_re (d k : ℕ) (hk : k ≤ 2*d) (ho : k % 2 ≠ 0) (a b : ℝ) :
    (((a:ℂ)^k) * ((b:ℂ)*Complex.I)^(2*d-k) *
      (Nat.choose (2*d) k:ℂ)).re = 0 := by
  let l := (2*d-k)/2
  have he : 2*d-k = 2*l+1 := by dsimp [l]; omega
  rw [he, mul_pow, pow_succ Complex.I, pow_mul Complex.I 2, Complex.I_sq]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_one,
    ← Complex.ofReal_natCast, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Exact binomial formula for the real part of an even complex power. -/
theorem even_complex_power_real (d : ℕ) (a b : ℝ) :
    (((a:ℂ)+(b:ℂ)*Complex.I)^(2*d)).re =
      ∑ m ∈ range (d+1), (-1:ℝ)^(d-m) * (Nat.choose (2*d) (2*m):ℝ) *
        (a^2)^m * (b^2)^(d-m) := by
  rw [add_pow, Complex.re_sum]
  let s := (range (d+1)).image (fun m => 2*m)
  have hs : s ⊆ range (2*d+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  rw [← sum_subset (s₁ := s) hs]
  · unfold s
    rw [sum_image (by intro i _ j _ h; change 2*i = 2*j at h; omega)]
    exact sum_congr rfl (fun m hm => even_term_re d m (by rw [mem_range] at hm; omega) a b)
  · intro i hi hni
    rw [mem_range] at hi
    have ho : i % 2 ≠ 0 := by
      intro he
      exact hni (mem_image.mpr ⟨i/2,by rw [mem_range]; omega,by omega⟩)
    exact odd_term_re d i (by omega) ho a b

/-- Extremal trigonometric evaluation of the signed binomial Bernstein
coefficients, i.e. (3.13) evaluated at t = cos²(theta). -/
theorem bernsteinAlternant_eval (d : ℕ) (θ : ℝ) :
    ∑ m ∈ range (d+1), bern d m (Real.cos θ ^ 2 : ℝ) * bernsteinAlternant d m =
      (Real.cos (2*(d:ℝ)*θ) : ℂ) := by
  have hs : 1 - Real.cos θ^2 = Real.sin θ^2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have h := even_complex_power_real d (Real.cos θ) (Real.sin θ)
  rw [← Complex.exp_ofReal_mul_I, ← Complex.exp_nat_mul] at h
  have he : (↑(2*d : ℕ):ℂ) * ((θ:ℂ)*Complex.I) =
      ((2*(d:ℝ)*θ : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I] at h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero] at h
  rw [h]
  push_cast
  apply sum_congr rfl
  intro m hm
  unfold bern bernsteinAlternant
  have hcs : (1:ℂ) - Complex.cos (θ:ℂ)^2 = Complex.sin (θ:ℂ)^2 := by
    exact_mod_cast hs
  rw [hcs]
  ring

/-- A homogeneous Lagrange numerator in the Bernstein variable. -/
noncomputable def bernsteinNumerator {J : Type} (t : J → ℝ) (s : Finset J) : ℝ[X] :=
  ∏ j ∈ s, (C (1-t j)*X - C (t j))

theorem bernsteinNumerator_degree {J : Type} (t : J → ℝ) (s : Finset J) :
    (bernsteinNumerator t s).natDegree ≤ s.card := by
  unfold bernsteinNumerator
  refine (natDegree_prod_le _ _).trans ?_
  have ht (j : J) : (C (1-t j)*X - C (t j)).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · simp
  calc
    _ ≤ ∑ j ∈ s, 1 := sum_le_sum (fun j _ => ht j)
    _ = _ := by simp

/-- The Bernstein coefficient of every Lagrange numerator has the
alternating sign needed in (3.11), including endpoint zero coefficients. -/
theorem bernsteinNumerator_sign {J : Type} (t : J → ℝ) (s : Finset J)
    (ht : ∀ j ∈ s, 0 ≤ t j ∧ t j ≤ 1) (m : ℕ) (hm : m ≤ s.card) :
    0 ≤ (-1:ℝ)^(s.card-m) * (bernsteinNumerator t s).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have he : m = 0 := by simpa using hm
    subst m
    simp [bernsteinNumerator]
  | insert j s hj ih =>
    have htj := ht j (mem_insert_self _ _)
    have hts (k) (hk : k ∈ s) := ht k (mem_insert_of_mem hk)
    have htj' : 0 ≤ 1-t j := sub_nonneg.mpr htj.2
    have hdeg := bernsteinNumerator_degree t s
    let P := bernsteinNumerator t s
    have he : bernsteinNumerator t (insert j s) = (C (1-t j)*X - C (t j))*P := by
      simp [bernsteinNumerator,prod_insert,hj,P]
    rw [he, card_insert_of_notMem hj]
    rw [sub_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul]
    cases m with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, zero_sub, Nat.sub_zero, pow_succ]
      have h := mul_nonneg htj.1 (ih hts 0 (Nat.zero_le s.card))
      change 0 ≤ t j*((-1:ℝ)^s.card * P.coeff 0) at h
      nlinarith only [h]
    | succ m =>
      rw [coeff_X_mul]
      have hm' : m ≤ s.card := by simpa [card_insert_of_notMem hj] using hm
      have h1 := mul_nonneg htj' (ih hts m hm')
      have h2 : 0 ≤ -((-1:ℝ)^(s.card-m) * (t j * P.coeff (m+1))) := by
        by_cases hm2 : m+1 ≤ s.card
        · have h := mul_nonneg htj.1 (ih hts (m+1) hm2)
          have hpow : (-1:ℝ)^(s.card-m) = (-1:ℝ)^(s.card-(m+1)) * (-1) := by
            rw [← pow_succ, show s.card-(m+1)+1 = s.card-m by omega]
          rw [hpow]
          nlinarith only [h]
        · have hz : P.coeff (m+1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))
          rw [hz]
          simp
      rw [show s.card+1-(m+1)=s.card-m by omega]
      nlinarith only [h1,h2]

/-- Top coefficient of the homogeneous numerator. -/
theorem bernsteinNumerator_top {J : Type} (t : J → ℝ) (s : Finset J) :
    (bernsteinNumerator t s).coeff s.card = ∏ j ∈ s, (1-t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bernsteinNumerator]
  | insert j s hj ih =>
    have he : bernsteinNumerator t (insert j s) = (C (1-t j)*X - C (t j)) *
          bernsteinNumerator t s := by simp [bernsteinNumerator,prod_insert,hj]
    rw [he,card_insert_of_notMem hj,prod_insert hj,sub_mul,coeff_sub,mul_assoc,
      coeff_C_mul,coeff_C_mul,coeff_X_mul,ih,
      coeff_eq_zero_of_natDegree_lt ((bernsteinNumerator_degree t s).trans_lt (Nat.lt_succ_self _)),
      mul_zero,sub_zero]

noncomputable def bernsteinDenominator (d : ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ k ∈ (range (d+1)).erase j, (t j-t k)

theorem bernsteinDenominator_sign (d : ℕ) (t : ℕ → ℝ)
    (ht : ∀ i j : ℕ, i < j → j ≤ d → t j < t i)
    (j : ℕ) (hj : j ≤ d) :
    0 < (-1:ℝ)^j * bernsteinDenominator d t j := by
  have h₁ : 0 < ∏ k ∈ range j, ((-1:ℝ)*(t j-t k)) :=
    prod_pos (fun k hk => mul_pos_of_neg_of_neg neg_one_lt_zero
      (sub_neg.mpr (ht k j (mem_range.mp hk) hj)))
  rw [prod_mul_distrib,prod_const,card_range] at h₁
  have h₂ : 0 < ∏ k ∈ Ioc j d, (t j-t k) :=
    prod_pos (fun k hk => sub_pos.mpr (ht j k (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2))
  have hu : (range (d+1)).erase j = range j ∪ Ioc j d := by
    ext k
    simp only [mem_erase,mem_range,mem_union,mem_Ioc]
    omega
  have hdis : Disjoint (range j) (Ioc j d) := by
    rw [disjoint_left]
    intro k hk hk'
    exact (not_lt_of_ge (mem_Ioc.mp hk').1.le) (mem_range.mp hk)
  rw [bernsteinDenominator,hu,prod_union hdis,← mul_assoc]
  exact mul_pos h₁ h₂

/-- The homogeneous Lagrange coefficient multiplying the node value. -/
noncomputable def bernsteinWeight (d : ℕ) (t : ℕ → ℝ) (j m : ℕ) : ℝ :=
  (bernsteinNumerator t ((range (d+1)).erase j)).coeff m /
    bernsteinDenominator d t j

theorem bernsteinWeight_sign (d : ℕ) (t : ℕ → ℝ) (ht : ∀ k ≤ d, 0 ≤ t k ∧ t k ≤ 1)
    (hanti : ∀ i j : ℕ, i < j → j ≤ d → t j < t i)
    (j m : ℕ) (hj : j ≤ d) (hm : m ≤ d) :
    0 ≤ (-1:ℝ)^(d-m+j) * bernsteinWeight d t j m := by
  let s := (range (d+1)).erase j
  have hc : s.card = d := by
    dsimp [s]
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega
  have hn := bernsteinNumerator_sign t s (fun k hk => ht k (by
    dsimp [s] at hk; have := mem_range.mp (mem_erase.mp hk).2; omega))
      m (by rw [hc]; exact hm)
  rw [hc] at hn
  have hden := bernsteinDenominator_sign d t hanti j hj
  have hv : ((-1:ℝ)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  unfold bernsteinWeight
  change 0 ≤ (-1:ℝ)^(d-m+j) * ((bernsteinNumerator t s).coeff m /
    bernsteinDenominator d t j)
  rw [pow_add]
  have hz : (-1:ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : bernsteinDenominator d t j ≠ 0 := by
    intro he
    rw [he,mul_zero] at hden
    exact (lt_irrefl 0) hden
  have he : (-1:ℝ)^(d-m)*(-1)^j * ((bernsteinNumerator t s).coeff m /
      bernsteinDenominator d t j) =
      ((-1:ℝ)^(d-m)*(bernsteinNumerator t s).coeff m) /
        ((-1)^j*bernsteinDenominator d t j) := by
    field_simp
    rw [hv,one_mul]
  rw [he]
  exact div_nonneg hn hden.le

/-- Change of variables t = z/(1+z) for a homogeneous Lagrange numerator. -/
theorem bernsteinNumerator_eval {J : Type} (t : J → ℝ) (s : Finset J) (r : ℝ)
    (hr : r ≠ 1) :
    (1-r)^s.card * (bernsteinNumerator t s).eval (r/(1-r)) =
      ∏ j ∈ s, (r-t j) := by
  unfold bernsteinNumerator
  rw [eval_prod, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  simp only [eval_sub,eval_mul,eval_C,eval_X]
  have h : 1-r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp
  ring

private lemma bernstein_eval_one (d : ℕ) (c : ℕ → ℂ) :
    (∑ r ∈ range (d+1), bern d r 1 * c r) = c d := by
  rw [sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · simp [bern]
  · intro j hj hne
    have hjd : j < d := by have := mem_range.mp hj; omega
    simp [bern,show d-j ≠ 0 by omega]

/-- Homogeneous degree-d Lagrange interpolation. We evaluate at finite
transformed nodes except t_0=1, where the leading coefficient is used.
This handles both endpoints without division by zero. -/
theorem bernsteinInterpolation (d : ℕ) (hd : 0 < d) (t : ℕ → ℝ)
    (ht0 : t 0 = 1)
    (hanti : ∀ i j : ℕ, i < j → j ≤ d → t j < t i)
    (c : ℕ → ℂ) (m : ℕ) (hm : m ≤ d) :
    c m = ∑ j ∈ range (d+1), (∑ r ∈ range (d+1), bern d r (t j) * c r) *
      (bernsteinWeight d t j m : ℂ) := by
  let S := range (d+1)
  let D := bernsteinDenominator d t
  let N := fun j : ℕ => bernsteinNumerator t (S.erase j)
  let H := fun r : ℝ => ∑ j ∈ S, bern d j r * c j
  let P : ℂ[X] := ∑ j ∈ S, C (c j) * X^j
  let Q : ℂ[X] := ∑ j ∈ S, C (H (t j)/(D j:ℂ)) * (N j).map Complex.ofRealHom
  have hcard (j : ℕ) (hj : j ∈ S) : (S.erase j).card = d := by rw [card_erase_of_mem hj]; simp [S]
  have hD (j : ℕ) (hj : j ∈ S) : D j ≠ 0 := by
    have h := bernsteinDenominator_sign d t hanti j (by dsimp [S] at hj; rw [mem_range] at hj; omega)
    intro he
    change D j = 0 at he
    change 0 < (-1:ℝ)^j * D j at h
    rw [he,mul_zero] at h
    exact (lt_irrefl 0) h
  have hPc (j : ℕ) (hj : j ∈ S) : P.coeff j = c j := by
    unfold P
    simp_rw [finsetSum_coeff,coeff_C_mul_X_pow]
    rw [sum_eq_single_of_mem j hj]
    · simp
    · intro k hk hkj
      simp [Ne.symm hkj]
  have hPd : P.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    exact (natDegree_C_mul_X_pow_le _ _).trans (by dsimp [S] at hj; rw [mem_range] at hj; omega)
  have hQd : Q.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans
      ((bernsteinNumerator_degree t (S.erase j)).trans_eq (hcard j hj)))
  have hQtop : Q.coeff d = c d := by
    unfold Q
    simp_rw [finsetSum_coeff,coeff_C_mul,coeff_map]
    have hprod (j : ℕ) (hj : j ∈ S) : (N j).coeff d = ∏ k ∈ S.erase j, (1-t k) := by
      rw [← hcard j hj]
      exact bernsteinNumerator_top t _
    rw [sum_eq_single_of_mem 0 (by simp [S])]
    · rw [hprod 0 (by simp [S]), ht0]
      have hD0 : D 0 = ∏ k ∈ S.erase 0, (1-t k) := by simp [D,bernsteinDenominator,ht0,S]
      rw [← hD0]
      have hH : H 1 = c d := bernstein_eval_one d c
      rw [hH]
      change c d / (D 0 : ℂ) * (D 0 : ℂ) = c d
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hD 0 (by simp [S])))
    · intro j hj hnj
      rw [hprod j hj,prod_eq_zero (mem_erase.mpr ⟨hnj.symm,by simp [S]⟩) (by rw [ht0,sub_self]),map_zero,mul_zero]
  have hPtop : P.coeff d = c d := hPc d (by simp [S])
  have hdiff : (P-Q).natDegree < d := by
    have hn := (natDegree_sub_le P Q).trans (max_le hPd hQd)
    by_contra! h
    have he := le_antisymm h hn
    have hz : (P-Q).coeff d = 0 := by rw [coeff_sub,hPtop,hQtop,sub_self]
    have hne : P-Q ≠ 0 := by
      intro h0
      rw [h0,natDegree_zero] at he
      omega
    exact (leadingCoeff_ne_zero.mpr hne) (by rw [← coeff_natDegree,← he,hz])
  have hPeval (r : ℝ) (hr : r ≠ 1) :
      ((1-r:ℝ):ℂ)^d * P.eval ((r/(1-r):ℝ):ℂ) = H r := by
    have hh : (1-(r:ℂ)) ≠ 0 := sub_ne_zero.mpr (by
      intro h; exact hr (Complex.ofReal_inj.mp (by simpa using h.symm)))
    unfold P H
    rw [eval_finsetSum,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ d := by dsimp [S] at hj; rw [mem_range] at hj; omega
    simp only [eval_mul,eval_C,eval_pow,eval_X,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div]
    rw [show (1-(r:ℂ))^d = (1-(r:ℂ))^j * (1-(r:ℂ))^(d-j) by
      rw [← pow_add,Nat.add_sub_of_le hj'],div_pow]
    unfold bern
    field_simp
  have hQeval (i : ℕ) (hi : i ∈ S) (hi0 : 0 < i) :
      ((1-t i:ℝ):ℂ)^d * Q.eval ((t i/(1-t i):ℝ):ℂ) = H (t i) := by
    have hi' : i ≤ d := by dsimp [S] at hi; rw [mem_range] at hi; omega
    have hti : t i ≠ 1 := (show t i < 1 from ht0 ▸ hanti 0 i hi0 hi').ne
    unfold Q
    rw [eval_finsetSum,mul_sum]
    have he (j : ℕ) (hj : j ∈ S) :
        ((1-t i:ℝ):ℂ)^d * ((N j).map Complex.ofRealHom).eval ((t i/(1-t i):ℝ):ℂ) =
          ((∏ k ∈ S.erase j, (t i-t k):ℝ):ℂ) := by
      rw [eval_map]
      change ((1-t i:ℝ):ℂ)^d * eval₂ Complex.ofRealHom
        (Complex.ofRealHom (t i/(1-t i))) (N j) = _
      rw [eval₂_at_apply]
      have hh := bernsteinNumerator_eval t (S.erase j) (t i) hti
      rw [hcard j hj] at hh
      change ((1-t i:ℝ):ℂ)^d * (((N j).eval (t i/(1-t i)):ℝ):ℂ) = _
      exact_mod_cast hh
    simp only [eval_mul,eval_C]
    simp_rw [mul_left_comm (((1-t i:ℝ):ℂ)^d) (_ / _)]
    rw [sum_congr rfl (fun j hj => by rw [he j hj])]
    rw [sum_eq_single_of_mem i hi]
    · change H (t i)/(D i:ℂ)*(D i:ℂ) = H (t i)
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hD i hi))
    · intro j hj hne
      rw [prod_eq_zero (mem_erase.mpr ⟨hne.symm,hi⟩) (sub_self _),Complex.ofReal_zero,mul_zero]
  let nodes : Fin d → ℂ := fun i => ((t (i.val+1)/(1-t (i.val+1)):ℝ):ℂ)
  have hnodes : Function.Injective nodes := by
    intro i j h
    have hi : i.val+1 ≤ d := by omega
    have hj : j.val+1 ≤ d := by omega
    have hi1 := (show t (i.val+1) < 1 from ht0 ▸ hanti 0 (i.val+1) (by omega) hi).ne
    have hj1 := (show t (j.val+1) < 1 from ht0 ▸ hanti 0 (j.val+1) (by omega) hj).ne
    have hh : t (i.val+1)/(1-t (i.val+1)) = t (j.val+1)/(1-t (j.val+1)) :=
      Complex.ofReal_inj.mp h
    have hcross := (div_eq_div_iff (sub_ne_zero.mpr hi1.symm) (sub_ne_zero.mpr hj1.symm)).mp hh
    have htie : t (i.val+1) = t (j.val+1) := by linarith only [hcross]
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact False.elim ((hanti (i.val+1) (j.val+1) (by omega) hj).ne htie.symm)
    · exact heq
    · exact False.elim ((hanti (j.val+1) (i.val+1) (by omega) hi).ne htie)
  have hab : P-Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hnodes _ (by simpa using hdiff)
    intro i
    let j := i.val+1
    have hj : j ∈ S := by dsimp [S,j]; rw [mem_range]; omega
    have hj0 : 0 < j := by dsimp [j]; omega
    have hj' : j ≤ d := by dsimp [j]; omega
    have hti : t j ≠ 1 := (show t j < 1 from ht0 ▸ hanti 0 j hj0 hj').ne
    have hb : (((1-t j:ℝ):ℂ)^d) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hti.symm))
    have h := (hPeval (t j) hti).trans (hQeval j hj hj0).symm
    have he := mul_left_cancel₀ hb h
    rw [eval_sub]
    exact sub_eq_zero.mpr he
  have he : P = Q := sub_eq_zero.mp hab
  have h := congrArg (fun p : ℂ[X] => p.coeff m) he
  rw [hPc m (mem_range.mpr (by omega))] at h
  unfold Q at h
  simp_rw [finsetSum_coeff,coeff_C_mul,coeff_map] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  unfold bernsteinWeight
  change H (t j)/(D j:ℂ)*((N j).coeff m:ℂ) =
    H (t j) * (((N j).coeff m / D j:ℝ):ℂ)
  push_cast
  ring

/-- The Chebyshev extrema in the Bernstein parameter t. -/
noncomputable def bernsteinNodes (d j : ℕ) : ℝ :=
  Real.cos ((j:ℝ)*Real.pi/(2*d))^2

theorem bernsteinNodes_mem (d j : ℕ) :
    0 ≤ bernsteinNodes d j ∧ bernsteinNodes d j ≤ 1 := by
  unfold bernsteinNodes
  refine ⟨sq_nonneg _, ?_⟩
  have h := Real.cos_sq_add_sin_sq ((j:ℝ)*Real.pi/(2*d))
  linarith only [h, sq_nonneg (Real.sin ((j:ℝ)*Real.pi/(2*d)))]

theorem bernsteinNodes_antitone (d : ℕ) (hd : 0 < d) :
    ∀ i j : ℕ, i < j → j ≤ d → bernsteinNodes d j < bernsteinNodes d i := by
  intro i j hij hj
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold bernsteinNodes
  simp only [Real.cos_sq]
  have he (k : ℕ) : 2*((k:ℝ)*Real.pi/(2*d)) = (k:ℝ)*Real.pi/d := by ring
  rw [he,he]
  have hl : (i:ℝ)*Real.pi/d < (j:ℝ)*Real.pi/d := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (by exact_mod_cast hij) Real.pi_pos) hd'
  have hupper : (j:ℝ)*Real.pi/d ≤ Real.pi := (div_le_iff₀ hd').mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ d by exact_mod_cast hj) Real.pi_pos.le])
  linarith only [Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hupper hl]

theorem bernsteinAlternant_nodes (d : ℕ) (hd : 0 < d) (j : ℕ) :
    (∑ m ∈ range (d+1), bern d m (bernsteinNodes d j) * bernsteinAlternant d m) =
      (-1:ℂ)^j := by
  unfold bernsteinNodes
  rw [bernsteinAlternant_eval,show 2*(d:ℝ)*((j:ℝ)*Real.pi/(2*d)) = j*Real.pi by
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp]
  exact_mod_cast Real.cos_nat_mul_pi j

theorem bernsteinWeight_abs_sum (d : ℕ) (hd : 0 < d) (m : ℕ) (hm : m ≤ d) :
    (∑ j ∈ range (d+1), |bernsteinWeight d (bernsteinNodes d) j m|) =
      (Nat.choose (2*d) (2*m):ℝ) := by
  let t := bernsteinNodes d
  let w := fun j => bernsteinWeight d t j m
  have hanti := bernsteinNodes_antitone d hd
  have h := bernsteinInterpolation d hd t (by simp [t,bernsteinNodes]) hanti (bernsteinAlternant d) m hm
  simp_rw [show ∀ j, (∑ r ∈ range (d+1), bern d r (t j) * bernsteinAlternant d r) = (-1:ℂ)^j
    from bernsteinAlternant_nodes d hd] at h
  have hR := congrArg Complex.re h
  unfold bernsteinAlternant at hR
  simp only [Complex.re_sum,← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_pow,
    ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re] at hR
  change (-1:ℝ)^(d-m) * ((2*d).choose (2*m):ℝ) =
    ∑ j ∈ range (d+1), (-1:ℝ)^j * w j at hR
  have sign (j : ℕ) (hj : j ∈ range (d+1)) : |w j| =
      (-1:ℝ)^(d-m) * ((-1:ℝ)^j * w j) := by
    have hs := bernsteinWeight_sign d t (fun k _ => bernsteinNodes_mem d k) hanti j m
      (by rw [mem_range] at hj; omega) hm
    have hp : |(-1:ℝ)^(d-m+j)| = 1 := by simp
    have he : |((-1:ℝ)^(d-m+j))*w j| = ((-1:ℝ)^(d-m+j))*w j := abs_of_nonneg hs
    rw [abs_mul,hp,one_mul,pow_add,mul_assoc] at he
    exact he
  change (∑ j ∈ range (d+1), |w j|) = _
  simp_rw [sum_congr rfl sign,← mul_sum,← hR,← mul_assoc,← pow_add,
    show d-m+(d-m)=2*(d-m) by omega,pow_mul]
  norm_num

/-- The sharp Bernstein coefficient inequality, with the exact binomial
constant of (3.9) and (3.13). The coefficients include the Bernstein
binomial factor, as in V07's definition of polar. -/
theorem bernsteinBoundExact (d : ℕ) (c : ℕ → ℂ) (M : ℝ)
    (_hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖∑ m ∈ range (d+1), bern d m t * c m‖ ≤ M)
    (m : ℕ) (hm : m ≤ d) :
    ‖c m‖ ≤ (Nat.choose (2*d) (2*m):ℝ)*M := by
  by_cases hd : d = 0
  · have hm0 : m = 0 := by omega
    subst d
    subst m
    simpa [bern] using h 1 (by norm_num) (by norm_num)
  let t := bernsteinNodes d
  have hi := bernsteinInterpolation d (Nat.pos_of_ne_zero hd) t (by simp [t,bernsteinNodes])
    (bernsteinNodes_antitone d (Nat.pos_of_ne_zero hd)) c m hm
  rw [hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (d+1), M * |bernsteinWeight d t j m| := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h (t j) (bernsteinNodes_mem d j).1
        (bernsteinNodes_mem d j).2) (abs_nonneg _)
    _ = _ := by
      rw [← mul_sum,bernsteinWeight_abs_sum d (Nat.pos_of_ne_zero hd) m hm,mul_comm]

/-- Mixed polarization in the unnormalized convention used by splitMatrix.
This replaces V07's weaker circle bound by exactly choose(2d,2m). -/
theorem polarBoundExact {X I : Type} [Fintype I] {n : ℕ}
    (d : ℕ) (s : I → Finset (Fin n)) (a : I → ℂ)
    (u : I → Fin n → X → ℂ) (hd : ∀ i, (s i).card ≤ d)
    (hc : ∀ i j, j ∉ s i → ∀ z, u i j z = 1)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ z : Fin n → X, ‖∑ i, a i * ∏ j, u i j (z j)‖ ≤ M)
    (x y : Fin n → X) (m : ℕ) (hm : m ≤ d) :
    ‖polar d s a u x y m‖ ≤ (Nat.choose (2*d) (2*m):ℝ)*M :=
  bernsteinBoundExact d _ M hM (polarSegment d s a u hd hc M hf x y) m hm

end CyclicBH
#print axioms CyclicBH.even_complex_power_real
#print axioms CyclicBH.bernsteinAlternant_eval
#print axioms CyclicBH.bernsteinNumerator_sign
#print axioms CyclicBH.bernsteinNumerator_top
#print axioms CyclicBH.bernsteinDenominator_sign
#print axioms CyclicBH.bernsteinWeight_sign
#print axioms CyclicBH.bernsteinInterpolation
#print axioms CyclicBH.bernsteinNodes_antitone
#print axioms CyclicBH.bernsteinAlternant_nodes
#print axioms CyclicBH.bernsteinWeight_abs_sum
#print axioms CyclicBH.bernsteinBoundExact
#print axioms CyclicBH.polarBoundExact
