import LPChunks.CrossFamilies

open scoped BigOperators

namespace PTInterlace

/-- Jensen's inequality for a finite average of vectors with the same
power budget. The weights are normalized explicitly. -/
theorem interlace_weighted_average_budget
    {K I : Type*} [Fintype K] [Fintype I]
    (f : K → I → ℝ) (w : K → ℝ) (r P : ℝ)
    (hr : 1 ≤ r) (hw : ∀ k, 0 ≤ w k) (hs : (∑ k, w k) = 1)
    (hf : ∀ k, (∑ i, |f k i|^r) ≤ P^r) :
    (∑ i, |∑ k, w k*f k i|^r) ≤ P^r := by
  have hc : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => |x|^r) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    change |a*x+b*y|^r ≤ a*|x|^r+b*|y|^r
    exact abs_rpow_convex_step r x y a b hr ha hb hab
  have hj (i : I) : |∑ k, w k*f k i|^r ≤ ∑ k, w k*|f k i|^r := by
    have hh := hc.map_sum_le (t := (Finset.univ : Finset K))
      (w := w) (p := fun k => f k i) (fun k _ => hw k) hs
      (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using hh
  calc
    _ ≤ ∑ i : I, ∑ k : K, w k*|f k i|^r :=
      Finset.sum_le_sum (fun i _ => hj i)
    _ = ∑ k : K, ∑ i : I, w k*|f k i|^r := Finset.sum_comm
    _ = ∑ k : K, w k*(∑ i : I, |f k i|^r) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ k : K, w k*P^r :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hf k) (hw k))
    _ = P^r := by rw [← Finset.sum_mul, hs, one_mul]

/-- For every even--odd pair, orient the product with the smaller
level first. Symmetrizing restores the two original mixed products. -/
noncomputable def interlaceOrientedEntry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : ℕ} (v : Fin M → Fin N → E) (k m : Fin N) (i j : Fin M) : ℝ :=
  if k < m then @inner ℝ E _ (v i k) (v j m)
  else @inner ℝ E _ (v i m) (v j k)

theorem interlace_oriented_entry_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N : ℕ} (v : Fin M → Fin N → E) (k m : Fin N) (i j : Fin M) :
    interlaceOrientedEntry v k m i j+interlaceOrientedEntry v k m j i =
      @inner ℝ E _ (v i k) (v j m)+@inner ℝ E _ (v i m) (v j k) := by
  by_cases h : k < m
  · simp only [interlaceOrientedEntry, if_pos h]
    rw [real_inner_comm (v j k) (v i m)]
  · simp only [interlaceOrientedEntry, if_neg h]
    rw [real_inner_comm (v j m) (v i k)]
    exact add_comm _ _

/-- The two means have the exact symmetrized mixed Gram matrix. -/
theorem interlace_mean_gram_identity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N J : ℕ} (v : Fin M → Fin N → E)
    (e o : Fin J → Fin N) (i j : Fin M) :
    let U := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (e k))
    let V := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (o k))
    let T := fun i j => (1/(2*(J : ℝ)^2)) *
      (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) i j)
    T i j + T j i =
      (1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j)) := by
  dsimp only
  have hsum :
      (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) i j) +
      (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) j i) =
      ∑ k : Fin J, ∑ l : Fin J,
        (@inner ℝ E _ (v i (e k)) (v j (o l))+
         @inner ℝ E _ (v i (o l)) (v j (e k))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    exact interlace_oriented_entry_identity v (e k) (o l) i j
  have hswap :
      (∑ l : Fin J, ∑ k : Fin J, @inner ℝ E _ (v i (o l)) (v j (e k))) =
      ∑ k : Fin J, ∑ l : Fin J, @inner ℝ E _ (v i (o l)) (v j (e k)) :=
    Finset.sum_comm
  have hcoeff : (1/(2*(J : ℝ)^2)) = (1/2)*(1/(J : ℝ))*(1/(J : ℝ)) := by
    by_cases hJ : (J : ℝ) = 0
    · simp [hJ]
    · field_simp [hJ]; ring
  have hUV :
      @inner ℝ E _ ((1/(J : ℝ)) • (∑ k : Fin J, v i (e k)))
        ((1/(J : ℝ)) • (∑ l : Fin J, v j (o l))) =
      (1/(J : ℝ))*(1/(J : ℝ))*
        (∑ k : Fin J, ∑ l : Fin J, @inner ℝ E _ (v i (e k)) (v j (o l))) := by
    rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp only [inner_sum]
    ring
  have hVU :
      @inner ℝ E _ ((1/(J : ℝ)) • (∑ l : Fin J, v i (o l)))
        ((1/(J : ℝ)) • (∑ k : Fin J, v j (e k))) =
      (1/(J : ℝ))*(1/(J : ℝ))*
        (∑ k : Fin J, ∑ l : Fin J, @inner ℝ E _ (v i (o l)) (v j (e k))) := by
    rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp only [inner_sum]
    rw [hswap]
    ring
  rw [hUV, hVU]
  calc
    _ = (1/(2*(J : ℝ)^2)) *
        ((∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) i j) +
         (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) j i)) := by ring
    _ = (1/(2*(J : ℝ)^2)) *
        (∑ k : Fin J, ∑ l : Fin J,
          (@inner ℝ E _ (v i (e k)) (v j (o l))+
           @inner ℝ E _ (v i (o l)) (v j (e k)))) := by rw [hsum]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hcoeff]
      ring

/-- The residual Gram decomposition is an exact bilinear identity. -/
theorem interlace_mean_residual_gram
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v x y : E) :
    @inner ℝ E _ ((1/2 : ℝ) • (u+v)) ((1/2 : ℝ) • (x+y)) =
      (1/2)*(@inner ℝ E _ u y+@inner ℝ E _ v x) +
        @inner ℝ E _ ((1/2 : ℝ) • (u-v)) ((1/2 : ℝ) • (x-y)) := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right]
  ring

#print axioms interlace_weighted_average_budget
#print axioms interlace_oriented_entry_identity
#print axioms interlace_mean_gram_identity
#print axioms interlace_mean_residual_gram


/-- The two parity families in the actual set of 2J levels. -/
def interlaceEvenLevel {J : ℕ} (k : Fin J) : Fin (2*J) :=
  ⟨2*k.val, by have hk := k.isLt; omega⟩

def interlaceOddLevel {J : ℕ} (k : Fin J) : Fin (2*J) :=
  ⟨2*k.val+1, by have hk := k.isLt; omega⟩

theorem interlace_even_ne_odd {J : ℕ} (k l : Fin J) :
    interlaceEvenLevel k ≠ interlaceOddLevel l := by
  intro he
  have hv := congrArg (fun t : Fin (2*J) => t.val) he
  change 2*k.val = 2*l.val+1 at hv
  omega

/-- Normalize the J² pairs and halve their average. The earlier
level is always used as the row vector, which is essential because
the cross-level estimate controls rows, not columns. -/
theorem interlace_oriented_average_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M N J : ℕ} (hJ : 0 < J) (I : Finset (Fin M))
    (v : Fin M → Fin N → E) (e o : Fin J → Fin N)
    (hne : ∀ k l, e k ≠ o l) (r P : ℝ) (hr : 1 ≤ r) (hP : 0 < P)
    (hcross : ∀ k m : Fin N, k < m → ∀ i : Fin M,
      (∑ j, |if j ∈ I then @inner ℝ E _ (v i k) (v j m) else 0|^r) ≤ P^r)
    (i : Fin M) :
    (∑ j, |if j ∈ I then (1/(2*(J : ℝ)^2)) *
      (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) i j)
      else 0|^r) ≤ (P/2)^r := by
  classical
  let w : Fin J × Fin J → ℝ := fun _ => 1/(J : ℝ)^2
  let f : (Fin J × Fin J) → Fin M → ℝ := fun s j =>
    if j ∈ I then interlaceOrientedEntry v (e s.1) (o s.2) i j else 0
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hw : ∀ s, 0 ≤ w s := fun _ => by dsimp [w]; positivity
  have hs : (∑ s, w s) = 1 := by
    calc
      _ = ((J : ℝ)*(J : ℝ))*(1/(J : ℝ)^2) := by
        simp [w, Fintype.card_prod, Nat.cast_mul]
      _ = 1 := by
        rw [← pow_two, ← mul_div_assoc, mul_one,
          div_self (pow_ne_zero 2 (ne_of_gt hJr))]
  have hf : ∀ s, (∑ j, |f s j|^r) ≤ P^r := by
    intro s
    by_cases hlt : e s.1 < o s.2
    · simpa only [f, interlaceOrientedEntry, if_pos hlt] using
        hcross (e s.1) (o s.2) hlt i
    · have hlt' : o s.2 < e s.1 :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hne s.1 s.2))
      simpa only [f, interlaceOrientedEntry, if_neg hlt] using
        hcross (o s.2) (e s.1) hlt' i
  have havg := interlace_weighted_average_budget f w r P hr hw hs hf
  have hpoint (j : Fin M) :
      (if j ∈ I then (1/(2*(J : ℝ)^2)) *
        (∑ k : Fin J, ∑ l : Fin J, interlaceOrientedEntry v (e k) (o l) i j)
        else 0) = (1/2)*(∑ s, w s*f s j) := by
    by_cases hj : j ∈ I
    · have he : (∑ s, w s*f s j) =
          (1/(J : ℝ)^2)*(∑ k : Fin J, ∑ l : Fin J,
            interlaceOrientedEntry v (e k) (o l) i j) := by
        calc
          _ = ∑ s : Fin J × Fin J, (1/(J : ℝ)^2) *
              interlaceOrientedEntry v (e s.1) (o s.2) i j := by
            simp only [w, f, if_pos hj]
          _ = (1/(J : ℝ)^2)*(∑ s : Fin J × Fin J,
                interlaceOrientedEntry v (e s.1) (o s.2) i j) :=
            (Finset.mul_sum _ _ _).symm
          _ = _ := by rw [Fintype.sum_prod_type]
      rw [if_pos hj, he]
      have hc : (1 : ℝ)/(2*(J : ℝ)^2) = (1/2)*(1/(J : ℝ)^2) := by
        rw [one_div_mul_one_div]
      rw [hc, mul_assoc]
    · simp [w, f, hj]
  have hhalf : (0 : ℝ) ≤ 1/2 := by norm_num
  calc
    _ = ∑ j : Fin M, (1/2 : ℝ)^r*|∑ s, w s*f s j|^r := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hpoint j, abs_mul, abs_of_nonneg hhalf,
        Real.mul_rpow hhalf (abs_nonneg _)]
    _ = (1/2 : ℝ)^r*(∑ j : Fin M, |∑ s, w s*f s j|^r) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (1/2 : ℝ)^r*P^r :=
      mul_le_mul_of_nonneg_left havg (Real.rpow_nonneg hhalf _)
    _ = (P/2)^r := by
      rw [← Real.mul_rpow hhalf hP.le]
      congr 1
      ring

/-- The manuscript's even--odd average, with all level indices and
the factor 1/(2J²) supplied rather than assumed. -/
theorem interlace_even_odd_average_rows
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (hJ : 0 < J) (I : Finset (Fin M))
    (v : Fin M → Fin (2*J) → E)
    (r P : ℝ) (hr : 1 ≤ r) (hP : 0 < P)
    (hcross : ∀ k m : Fin (2*J), k < m → ∀ i : Fin M,
      (∑ j, |if j ∈ I then @inner ℝ E _ (v i k) (v j m) else 0|^r) ≤ P^r)
    (i : Fin M) :
    (∑ j, |if j ∈ I then (1/(2*(J : ℝ)^2)) *
      (∑ k : Fin J, ∑ l : Fin J,
        interlaceOrientedEntry v (interlaceEvenLevel k) (interlaceOddLevel l) i j)
      else 0|^r) ≤ (P/2)^r :=
  interlace_oriented_average_rows hJ I v interlaceEvenLevel interlaceOddLevel
    interlace_even_ne_odd r P hr hP hcross i

#print axioms interlace_even_ne_odd
#print axioms interlace_oriented_average_rows
#print axioms interlace_even_odd_average_rows


/-- The oriented average and column deletion give a common retained
set for the mixed Gram matrix, with the exact intermediate radius. -/
theorem interlace_cross_matrix_budget
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (hJ : 0 < J) (I0 : Finset (Fin M))
    (v : Fin M → Fin (2*J) → E)
    (r P0 omega : ℝ) (hr : 1 ≤ r) (hP0 : 0 < P0)
    (homega : 0 < omega)
    (hI0 : (1-omega/4)*(M : ℝ) ≤ (I0.card : ℝ))
    (hcross : ∀ k m : Fin (2*J), k < m → ∀ i : Fin M,
      (∑ j, |if j ∈ I0 then @inner ℝ E _ (v i k) (v j m) else 0|^r) ≤ P0^r) :
    let U := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
    let V := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
    let B := fun i j => (1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j))
    ∃ I : Finset (Fin M), I ⊆ I0 ∧
      (1-omega/2)*(M : ℝ) ≤ (I.card : ℝ) ∧
      (∀ i j, B i j = B j i) ∧
      ∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤
        (P0/2+(4/omega)^(1/r)*(P0/2))^r := by
  classical
  dsimp only
  let T0 := fun i j : Fin M => (1/(2*(J : ℝ)^2)) *
    (∑ k : Fin J, ∑ l : Fin J,
      interlaceOrientedEntry v (interlaceEvenLevel k) (interlaceOddLevel l) i j)
  let T := fun i j : Fin M => if j ∈ I0 then T0 i j else 0
  let A : ℝ := P0/2
  let C : ℝ := (4/omega)^(1/r)*A
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hrow : ∀ i, (∑ j, |T i j|^r) ≤ A^r := by
    intro i
    exact interlace_even_odd_average_rows hJ I0 v r P0 hr hP0 hcross i
  obtain ⟨I, hsub, hdiscard, hcol⟩ :=
    interlace_discard_columns I0 T r A omega hr hA homega hrow
  have hcard : ((I0 \ I).card : ℝ)+(I.card : ℝ) = (I0.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hsize : (1-omega/2)*(M : ℝ) ≤ (I.card : ℝ) := by
    nlinarith only [hcard, hdiscard, hI0]
  obtain ⟨_, hB⟩ := interlace_symmetrized_budget I T r A C hr hA hC
    (fun i _ => hrow i) hcol
  let U := fun i : Fin M => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
  let V := fun i : Fin M => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
  let B := fun i j : Fin M =>
    (1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j))
  have hidentity : ∀ i j, T0 i j+T0 j i = B i j := by
    intro i j
    exact interlace_mean_gram_identity v interlaceEvenLevel interlaceOddLevel i j
  refine ⟨I, hsub, hsize, ?_, ?_⟩
  · intro i j
    change B i j = B j i
    rw [← hidentity i j, ← hidentity j i, add_comm]
  · intro i hi
    have he : ∀ j, (if j ∈ I then T i j+T j i else 0) =
        if j ∈ I then B i j else 0 := by
      intro j
      by_cases hj : j ∈ I
      · have hi0 := hsub hi
        have hj0 := hsub hj
        simpa only [if_pos hj, T, if_pos hi0, if_pos hj0] using hidentity i j
      · simp only [if_neg hj]
    change (∑ j, |if j ∈ I then B i j else 0|^r) ≤ (A+C)^r
    simpa only [he] using hB i hi

/-- The intermediate radius is dominated by the constant P in the
manuscript. In fact the elementary estimate below gives 25 in place
of 40, so there is no endpoint issue in the stated constant. -/
theorem interlace_cross_matrix_constant (J omega Lstar R r : ℝ)
    (hJ : 1 ≤ J) (homega : 0 < omega) (hw : omega ≤ 1/2)
    (hL : 0 ≤ Lstar) (hR : 0 ≤ R) (hr : 1 ≤ r) :
    let P0 := (2+8*J/omega)*Lstar*R
    P0/2+(4/omega)^(1/r)*(P0/2) ≤ 40*J*omega^(-2 : ℝ)*Lstar*R := by
  dsimp only
  let P0 := (2+8*J/omega)*Lstar*R
  have hJ0 : 0 ≤ J := by linarith
  have hJw : omega ≤ J := by linarith
  have hbase : 1 ≤ 4/omega := by
    apply (le_div_iff₀ homega).2
    linarith
  have hr0 : 0 < r := by linarith
  have hexp : 1/r ≤ 1 := (div_le_one hr0).2 hr
  have hp : (4/omega)^(1/r) ≤ 4/omega := by
    calc
      _ ≤ (4/omega)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase hexp
      _ = _ := Real.rpow_one _
  have hP0 : 0 ≤ P0 := by dsimp [P0]; positivity
  have hfirst : 2+8*J/omega ≤ 10*J/omega := by
    have h : (1 : ℝ) ≤ J/omega := (le_div_iff₀ homega).2 (by simpa only [one_mul] using hJw)
    have he : 10*J/omega = 10*(J/omega) := by ring
    have he' : 8*J/omega = 8*(J/omega) := by ring
    rw [he, he']
    linarith only [h]
  have hsecond : (1+4/omega)/2 ≤ (5/2)/omega := by
    apply (le_div_iff₀ homega).2
    calc
      ((1+4/omega)/2)*omega = (omega+4)/2 := by
        have hcancel : (4/omega)*omega = 4 :=
          div_mul_cancel₀ _ (ne_of_gt homega)
        calc
          _ = (omega+(4/omega)*omega)/2 := by ring
          _ = _ := by rw [hcancel]
      _ ≤ 5/2 := by linarith only [hw]
  have hPbound : P0 ≤ (10*J/omega)*Lstar*R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfirst hL) hR
  have hs0 : 0 ≤ (1+4/omega)/2 := by positivity
  change P0/2+(4/omega)^(1/r)*(P0/2) ≤ _
  calc
    _ ≤ P0/2+(4/omega)*(P0/2) :=
      add_le_add_left (mul_le_mul_of_nonneg_right hp (by positivity)) _
    _ = ((1+4/omega)/2)*P0 := by ring
    _ ≤ ((1+4/omega)/2)*((10*J/omega)*Lstar*R) :=
      mul_le_mul_of_nonneg_left hPbound hs0
    _ ≤ ((5/2)/omega)*((10*J/omega)*Lstar*R) :=
      mul_le_mul_of_nonneg_right hsecond (by positivity)
    _ = 25*J*(omega^2)⁻¹*Lstar*R := by
      field_simp [ne_of_gt homega]; ring
    _ ≤ 40*J*(omega^2)⁻¹*Lstar*R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (25 : ℝ) ≤ 40) hJ0)
            (inv_nonneg.mpr (sq_nonneg omega))) hL) hR
    _ = 40*J*omega^(-2 : ℝ)*Lstar*R := by
      rw [Real.rpow_neg homega.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

#print axioms interlace_cross_matrix_budget
#print axioms interlace_cross_matrix_constant


/-- A mean of J vectors in the Hilbert unit ball remains in that ball. -/
theorem interlace_unit_mean_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : ℕ} (hJ : 0 < J) (f : Fin J → E)
    (hf : ∀ k, ‖f k‖ ≤ 1) :
    ‖(1/(J : ℝ)) • (∑ k : Fin J, f k)‖ ≤ 1 := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hcoef : 0 ≤ 1/(J : ℝ) := (one_div_pos.mpr hJr).le
  have hsum : ‖∑ k : Fin J, f k‖ ≤ (J : ℝ) := by
    calc
      _ ≤ ∑ k : Fin J, ‖f k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin J, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hf k)
      _ = _ := by simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
  calc
    _ ≤ (1/(J : ℝ))*(J : ℝ) := mul_le_mul_of_nonneg_left hsum hcoef
    _ = 1 := by rw [div_mul_cancel₀ _ (ne_of_gt hJr)]

/-- The mixed Gram matrix of the even and odd means has entries in
[-1,1], independently of the row budget and discarded labels. -/
theorem interlace_mean_gram_entry_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (hJ : 0 < J) (v : Fin M → Fin (2*J) → E)
    (hv : ∀ i m, ‖v i m‖ ≤ 1) (i j : Fin M) :
    let U := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
    let V := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
    |(1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j))| ≤ 1 := by
  dsimp only
  let U := fun i : Fin M => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
  let V := fun i : Fin M => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
  have hU : ∀ i, ‖U i‖ ≤ 1 :=
    fun i => interlace_unit_mean_norm hJ (fun k => v i (interlaceEvenLevel k))
      (fun k => hv i (interlaceEvenLevel k))
  have hV : ∀ i, ‖V i‖ ≤ 1 :=
    fun i => interlace_unit_mean_norm hJ (fun k => v i (interlaceOddLevel k))
      (fun k => hv i (interlaceOddLevel k))
  have hUV : |@inner ℝ E _ (U i) (V j)| ≤ 1 := by
    calc
      _ ≤ ‖U i‖*‖V j‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 : ℝ)*1 := mul_le_mul (hU i) (hV j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hVU : |@inner ℝ E _ (V i) (U j)| ≤ 1 := by
    calc
      _ ≤ ‖V i‖*‖U j‖ := abs_real_inner_le_norm _ _
      _ ≤ (1 : ℝ)*1 := mul_le_mul (hV i) (hU j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  change |(1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j))| ≤ 1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  calc
    _ ≤ (1/2)*(|@inner ℝ E _ (U i) (V j)|+|@inner ℝ E _ (V i) (U j)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1/2)*(1+1) := mul_le_mul_of_nonneg_left (add_le_add hUV hVU) (by norm_num)
    _ = 1 := by norm_num

/-- Combine the two independent properties required of B: the
pointwise bound and the uniform row budget, with a single set I. -/
theorem interlace_cross_matrix_properties
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M J : ℕ} (hJ : 0 < J) (I0 : Finset (Fin M))
    (v : Fin M → Fin (2*J) → E)
    (r Lstar R omega : ℝ) (hr : 1 ≤ r) (hL : 0 < Lstar)
    (hR : 0 < R) (homega : 0 < omega) (hw : omega ≤ 1/2)
    (hI0 : (1-omega/4)*(M : ℝ) ≤ (I0.card : ℝ))
    (hv : ∀ i m, ‖v i m‖ ≤ 1)
    (hcross : ∀ k m : Fin (2*J), k < m → ∀ i : Fin M,
      (∑ j, |if j ∈ I0 then @inner ℝ E _ (v i k) (v j m) else 0|^r) ≤
        ((2+8*(J : ℝ)/omega)*Lstar*R)^r) :
    let U := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceEvenLevel k))
    let V := fun i => (1/(J : ℝ)) • (∑ k : Fin J, v i (interlaceOddLevel k))
    let B := fun i j => (1/2)*(@inner ℝ E _ (U i) (V j)+@inner ℝ E _ (V i) (U j))
    ∃ I : Finset (Fin M), I ⊆ I0 ∧
      (1-omega/2)*(M : ℝ) ≤ (I.card : ℝ) ∧
      (∀ i j, B i j = B j i) ∧ (∀ i j, |B i j| ≤ 1) ∧
      ∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤
        (40*(J : ℝ)*omega^(-2 : ℝ)*Lstar*R)^r := by
  classical
  dsimp only
  let P0 := (2+8*(J : ℝ)/omega)*Lstar*R
  have hJr : 1 ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have hP0 : 0 < P0 := by dsimp [P0]; positivity
  obtain ⟨I, hsub, hsize, hsym, hrow⟩ :=
    interlace_cross_matrix_budget hJ I0 v r P0 omega hr hP0 homega hI0 hcross
  have hC := interlace_cross_matrix_constant (J : ℝ) omega Lstar R r
    hJr homega hw hL.le hR.le hr
  have hbase : 0 ≤ P0/2+(4/omega)^(1/r)*(P0/2) := by positivity
  have hp := Real.rpow_le_rpow hbase hC (show 0 ≤ r by linarith)
  refine ⟨I, hsub, hsize, hsym, ?_, ?_⟩
  · intro i j
    exact interlace_mean_gram_entry_bound hJ v hv i j
  · intro i hi
    exact (hrow i hi).trans hp

#print axioms interlace_unit_mean_norm
#print axioms interlace_mean_gram_entry_bound
#print axioms interlace_cross_matrix_properties


/-- Convert the initial strict discard bound to the exact cardinality
hypothesis used by the cross-matrix construction. The threshold itself
belongs to the retained set. -/
theorem interlace_initial_retained_card {M : ℕ}
    (theta : Fin M → ℝ) (omega : ℝ)
    (hdiscard : ((Finset.univ.filter (fun j => theta j < 1/2)).card : ℝ)
      ≤ omega*(M : ℝ)/4) :
    let I0 := Finset.univ.filter (fun j => (1/2 : ℝ) ≤ theta j)
    (1-omega/4)*(M : ℝ) ≤ (I0.card : ℝ) ∧
      ∀ j ∈ I0, (1/2 : ℝ) ≤ theta j := by
  classical
  dsimp only
  let I0 : Finset (Fin M) := Finset.univ.filter (fun j => (1/2 : ℝ) ≤ theta j)
  let D0 : Finset (Fin M) := Finset.univ.filter (fun j => theta j < 1/2)
  have hs : I0 ⊆ (Finset.univ : Finset (Fin M)) := Finset.subset_univ _
  have he : (Finset.univ : Finset (Fin M)) \ I0 = D0 := by
    ext j
    simp [I0, D0, not_le]
  have hn : D0.card + I0.card = M := by
    have h := Finset.card_sdiff_add_card_eq_card hs
    rw [he] at h
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hc : (D0.card : ℝ) + (I0.card : ℝ) = (M : ℝ) := by
    exact_mod_cast hn
  have hd : (D0.card : ℝ) ≤ omega*(M : ℝ)/4 := hdiscard
  change (1-omega/4)*(M : ℝ) ≤ (I0.card : ℝ) ∧
    ∀ j ∈ I0, (1/2 : ℝ) ≤ theta j
  refine ⟨?_, ?_⟩
  · calc
      (1-omega/4)*(M : ℝ) = (M : ℝ)-omega*(M : ℝ)/4 := by ring
      _ ≤ (I0.card : ℝ) := by linarith only [hc, hd]
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

#print axioms interlace_initial_retained_card

end PTInterlace

