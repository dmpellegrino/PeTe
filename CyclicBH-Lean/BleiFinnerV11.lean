import CyclicBH_V10

namespace CyclicBH
open Finset

/-- Uniform average over a nonempty finite type. -/
noncomputable def finiteAvg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card X : ℝ)

lemma finiteAvg_nonneg {X : Type} [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ finiteAvg f := by
  unfold finiteAvg
  exact div_nonneg (sum_nonneg fun x _ => hf x) (by positivity)

lemma finiteAvg_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) :
    finiteAvg (fun _ : X => c) = c := by
  unfold finiteAvg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  field_simp

/-- One-coordinate Finner step: only the factors active in that coordinate
consume the Hölder budget; the other factors are constant. -/
theorem finnerOneCoordinate {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (w : I → ℝ) (active : I → Prop) [DecidablePred active] (f : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i x, 0 ≤ f i x)
    (hcover : (∑ i, if active i then w i else 0) = 1)
    (hinactive : ∀ i, ¬ active i → ∀ x z, f i x = f i z) :
    finiteAvg (fun x => ∏ i, (f i x) ^ w i) ≤
      ∏ i, (finiteAvg (f i)) ^ w i := by
  classical
  let x0 : X := Classical.choice inferInstance
  let u : I → ℝ := fun i => if active i then w i else 0
  let v : I → ℝ := fun i => if active i then 0 else w i
  let N : ℝ := Fintype.card X
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos (α := X)
  have hu (i) : 0 ≤ u i := by
    unfold u
    split_ifs
    · exact hw i
    · exact le_rfl
  have eu (i x) : (f i x)^w i = (f i x)^u i * (f i x0)^v i := by
    by_cases hi : active i
    · simp [u,v,hi]
    · simp [u,v,hi,hinactive i hi x x0]
  have em (i) : (finiteAvg (f i))^w i = (finiteAvg (f i))^u i * (f i x0)^v i := by
    by_cases hi : active i
    · simp [u,v,hi]
    · have he : f i = fun _ => f i x0 := funext fun x => hinactive i hi x x0
      have hmean : finiteAvg (f i) = f i x0 := by rw [he]; exact finiteAvg_const _
      simp [u,v,hi,hmean]
  let g (i : I) (x : X) : ℝ := f i x / N
  have hg (i x) : 0 ≤ g i x := div_nonneg (hf i x) hN.le
  have H := weightedHolder_nonnegative u g hu hcover hg
  have hbridge (x : X) : (∏ i, (g i x)^u i) = (∏ i, (f i x)^u i)/N := by
    unfold g
    simp_rw [Real.div_rpow (hf _ _) hN.le]
    rw [prod_div_distrib, ← Real.rpow_sum_of_pos hN, hcover, Real.rpow_one]
  have hmg (i) : (∑ x, g i x) = finiteAvg (f i) := by
    unfold g finiteAvg N
    rw [sum_div]
  simp_rw [hbridge, hmg] at H
  rw [← sum_div] at H
  change finiteAvg (fun x => ∏ i, (f i x)^u i) ≤ ∏ i, (finiteAvg (f i))^u i at H
  simp_rw [eu, em, prod_mul_distrib]
  unfold finiteAvg
  rw [← sum_mul, mul_div_right_comm]
  have hc : 0 ≤ ∏ i, (f i x0)^v i := prod_nonneg fun i _ => Real.rpow_nonneg (hf i x0) _
  change finiteAvg (fun x => ∏ i, (f i x)^u i) * _ ≤ _
  exact mul_le_mul_of_nonneg_right H hc

lemma finiteAvg_mono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    finiteAvg f ≤ finiteAvg g := by
  unfold finiteAvg
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma finiteAvg_cons {X : Type} [Fintype X] (n : ℕ) (f : (Fin (n+1) → X) → ℝ) :
    finiteAvg f = finiteAvg (fun y : Fin n → X => finiteAvg (fun x : X => f (Fin.cons x y))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  unfold finiteAvg
  rw [← e.sum_comp f, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  have he (x : X) (y : Fin n → X) : e (x,y) = Fin.cons x y := by
    funext j
    exact Fin.consEquiv_apply (fun _ => X) (x,y) j
  simp_rw [he]
  rw [sum_comm, ← sum_div]
  ring

/-- Finner's inequality for uniform probability on a finite product.
The active-factor weights in each coordinate sum to one. -/
theorem finnerNormalized {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n : ℕ) (S : I → Finset (Fin n)) (F : I → (Fin n → X) → ℝ)
    (hnon : ∀ i y, 0 ≤ F i y)
    (hcover : ∀ j : Fin n, (∑ i, if j ∈ S i then w i else 0) = 1)
    (hdep : ∀ i y z, (∀ j ∈ S i, y j = z j) → F i y = F i z) :
    finiteAvg (fun y => ∏ i, (F i y) ^ w i) ≤ ∏ i, (finiteAvg (F i)) ^ w i := by
  classical
  induction n with
  | zero =>
    let y0 : Fin 0 → X := Fin.elim0
    have he (i) : F i = fun _ => F i y0 := by
      funext y
      rw [show y = y0 by exact Subsingleton.elim _ _]
    have hp : (fun y : Fin 0 → X => ∏ i, (F i y)^w i) =
        fun _ => ∏ i, (F i y0)^w i := by
      funext y
      rw [show y = y0 by exact Subsingleton.elim _ _]
    rw [hp, finiteAvg_const]
    apply le_of_eq
    apply prod_congr rfl
    intro i _
    conv_rhs => rw [he i, finiteAvg_const]
  | succ n ih =>
    let S' (i : I) := univ.filter fun j : Fin n => j.succ ∈ S i
    let G (i : I) (y : Fin n → X) := finiteAvg (fun x : X => F i (Fin.cons x y))
    have hcover' (j : Fin n) : (∑ i, if j ∈ S' i then w i else 0) = 1 := by
      simpa [S'] using hcover j.succ
    have hnon' (i y) : 0 ≤ G i y := finiteAvg_nonneg _ (fun x => hnon i (Fin.cons x y))
    have hdep' (i) (y z : Fin n → X) (h : ∀ j ∈ S' i, y j = z j) : G i y = G i z := by
      unfold G
      apply congrArg finiteAvg
      funext x
      apply hdep
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro _
        simp
      · intro hk
        simpa only [Fin.cons_succ] using h k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    have hcoord (y : Fin n → X) :
        finiteAvg (fun x : X => ∏ i, (F i (Fin.cons x y))^w i) ≤
          ∏ i, (G i y)^w i := by
      apply finnerOneCoordinate w (fun i => 0 ∈ S i) (fun i x => F i (Fin.cons x y)) hw
        (fun i x => hnon i _) (hcover 0)
      intro i hi x z
      apply hdep
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        exact (hi hj).elim
      · intro _
        simp
    rw [finiteAvg_cons]
    calc
      _ ≤ finiteAvg (fun y => ∏ i, (G i y)^w i) := finiteAvg_mono hcoord
      _ ≤ ∏ i, (finiteAvg (G i))^w i := ih S' G hnon' hcover' hdep'
      _ = _ := by
        apply prod_congr rfl
        intro i _
        rw [finiteAvg_cons n (F i)]


lemma finiteAvg_restrict {X : Type} [Fintype X] [Nonempty X] {n : ℕ}
    (S : Finset (Fin n)) (f : (S → X) → ℝ) :
    finiteAvg (fun y : Fin n → X => f (fun j : S => y j.val)) = finiteAvg f := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun j : Fin n => j ∈ S) (fun _ => X)
  have he (a : S → X) (b : {j : Fin n // j ∉ S} → X) :
      (fun j : S => e.symm (a,b) j.val) = a := by
    funext j
    simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
  unfold finiteAvg
  rw [← e.symm.sum_comp, ← Fintype.card_congr e.symm, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hC : 0 < (Fintype.card ({j : Fin n // j ∉ S} → X) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := {j : Fin n // j ∉ S} → X)
  field_simp

/-- Finner's unnormalized product inequality over a fractional partition
of the finite coordinate set. -/
theorem finnerProduct {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (n : ℕ) (S : I → Finset (Fin n)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : (i : I) → (S i → X) → ℝ) (hf : ∀ i y, 0 ≤ f i y)
    (hcover : ∀ j : Fin n, (∑ i, if j ∈ S i then w i else 0) = 1) :
    (∑ y : Fin n → X, ∏ i, (f i (fun j => y j.val)) ^ w i) ≤
      ∏ i, (∑ y, f i y) ^ w i := by
  classical
  have hdep (i : I) (y z : Fin n → X) (h : ∀ j ∈ S i, y j = z j) :
      f i (fun j => y j.val) = f i (fun j => z j.val) := by
    congr 1
    funext j
    exact h j.val j.property
  have H := finnerNormalized w hw n S (fun i y => f i (fun j => y j.val))
    (fun i y => hf i _) hcover hdep
  simp_rw [finiteAvg_restrict] at H
  let C : ℝ := Fintype.card X
  have hC : 0 < C := by unfold C; exact_mod_cast Fintype.card_pos (α := X)
  have hsum : ∑ i, ((S i).card : ℝ) * w i = n := by
    calc
      _ = ∑ i, ∑ j : Fin n, if j ∈ S i then w i else 0 := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        have hS : (univ.filter fun j => j ∈ S i) = S i := by ext j; simp
        rw [hS, sum_const, nsmul_eq_mul]
      _ = ∑ j : Fin n, ∑ i, if j ∈ S i then w i else 0 := sum_comm
      _ = _ := by simp_rw [hcover]; simp
  have hcard (i : I) : (Fintype.card (S i → X) : ℝ) = C ^ (S i).card := by
    unfold C
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  have hfull : (Fintype.card (Fin n → X) : ℝ) = C^n := by simp [C, Nat.cast_pow]
  unfold finiteAvg at H
  rw [hfull] at H
  simp_rw [hcard] at H
  simp_rw [Real.div_rpow (sum_nonneg fun y _ => hf _ y) (pow_nonneg hC.le _)] at H
  rw [prod_div_distrib] at H
  have hprod : (∏ i, (C^(S i).card)^w i) = C^n := by
    simp_rw [← Real.rpow_natCast_mul hC.le]
    rw [← Real.rpow_sum_of_pos hC, hsum, Real.rpow_natCast]
  rw [hprod] at H
  exact (div_le_div_iff_of_pos_right (pow_pos hC n)).mp H


abbrev uniformSubsets (d m : ℕ) := {S : Finset (Fin d) // S.card = m}

/-- All m-subsets of d coordinates, each with weight d/(m*choose d m),
form an exact fractional partition. -/
theorem uniformSubsetCover (d m : ℕ) (hm : 0 < m) (hmd : m ≤ d) (j : Fin d) :
    (∑ S : uniformSubsets d m, if j ∈ S.val then
      (d : ℝ)/(m * Fintype.card (uniformSubsets d m)) else 0) = 1 := by
  classical
  let I := uniformSubsets d m
  let k : ℝ := Fintype.card I
  let t : ℝ := (d : ℝ)/(m*k)
  let cover (x : Fin d) : ℝ := ∑ S : I, if x ∈ S.val then t else 0
  have hk : 0 < k := by
    unfold k I
    rw [Fintype.card_finset_len, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hmd
  have hm' : 0 < (m : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hm.trans_le hmd
  have hsym (l : Fin d) : cover l = cover j := by
    let e := (Equiv.swap j l).finsetCongr
    let E : I ≃ I := e.subtypeEquiv (fun S => by rw [Equiv.finsetCongr_apply, card_map])
    have hmem (S : I) : l ∈ (E S).val ↔ j ∈ S.val := by
      change l ∈ e S.val ↔ j ∈ S.val
      unfold e
      rw [Equiv.finsetCongr_apply, mem_map]
      constructor
      · rintro ⟨x,hx,he⟩
        have he' : x = j := (Equiv.swap j l).injective
          (he.trans (Equiv.swap_apply_left j l).symm)
        simpa [he'] using hx
      · intro hj
        exact ⟨j,hj,Equiv.swap_apply_left j l⟩
    unfold cover
    rw [← E.sum_comp (fun S => if l ∈ S.val then t else 0)]
    apply sum_congr rfl
    intro S _
    simp only [hmem S]
  have htot : ∑ x, cover x = d := by
    unfold cover
    rw [sum_comm]
    calc
      _ = ∑ _S : I, (m : ℝ)*t := by
        apply sum_congr rfl
        intro S _
        rw [← sum_filter]
        have he : (univ.filter fun x => x ∈ S.val) = S.val := by ext x; simp
        rw [he, sum_const, nsmul_eq_mul, S.property]
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        change k*(m*t) = _
        unfold t
        field_simp
  have he : (∑ x, cover x) = ∑ _x : Fin d, cover j := sum_congr rfl (fun x _ => hsym x)
  rw [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  change cover j = 1
  nlinarith only [htot, hd']


/-- Uniform-max consequence of the exact overlapping Blei inequality.
This is the form used by the sharp recurrence. -/
theorem uniformBlockBlei {A : Type} [Fintype A] [DecidableEq A] {d m : ℕ}
    (hm : 0 < m) (hmd : m ≤ d) (b : (Fin d → A) → ℝ) (hb : ∀ y, 0 ≤ b y)
    (M : ℝ) (hM : 0 < M)
    (hrow : ∀ S : Finset (Fin d), S.card = m →
      (∑ x : (S → A), row (fun y : Fin d → A => fun j : S => y j) b x ^
        ((m : ℝ)/(m+1))) ≤ M ^ (2*(m : ℝ)/(m+1))) :
    ∑ y, b y ^ (2*(d : ℝ)/(d+1)) ≤ M ^ (2*(d : ℝ)/(d+1)) := by
  classical
  by_cases hA : Nonempty A
  · letI : Nonempty A := hA
    let I := uniformSubsets d m
    let S (i : I) := i.val
    let k : ℝ := Fintype.card I
    have hk : 0 < k := by
      unfold k I
      rw [Fintype.card_finset_len, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hmd
    letI : Nonempty I := Fintype.card_pos_iff.mp (by unfold k at hk; exact_mod_cast hk)
    have hm' : 0 < (m : ℝ) := by positivity
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hm.trans_le hmd
    let t := (d : ℝ)/(m*k)
    let p (i : I) (y : Fin d → A) : S i → A := fun j => y j.val
    let B (_ : I) := M^(2*(m : ℝ)/(m+1))
    let f (i : I) (x : S i → A) := row (p i) b x ^ ((m : ℝ)/(m+1))
    have hf (i x) : 0 ≤ f i x := Real.rpow_nonneg (row_nonneg _ _ _) _
    have hB (i) : 0 < B i := Real.rpow_pos_of_pos hM _
    have ht : 0 ≤ t := by unfold t; positivity
    have hcov (j : Fin d) : (∑ i : I, if j ∈ S i then t else 0) = 1 := uniformSubsetCover d m hm hmd j
    have hH := finnerProduct d S (fun _ => t) (fun _ => ht) f hf hcov
    have hF (i : I) : ∑ x, f i x ≤ B i := hrow (S i) i.property
    have hprod : (∑ y, ∏ i, (f i (p i y))^t) ≤ ∏ i, (B i)^t := by
      refine hH.trans (prod_le_prod ?_ ?_)
      · intro i _
        exact Real.rpow_nonneg (sum_nonneg fun x _ => hf i x) _
      · intro i _
        exact Real.rpow_le_rpow (sum_nonneg fun x _ => hf i x) (hF i) ht
    have H := bleiOverlap_of_fiberProduct (m : ℝ) (d : ℝ) hm' hd' p b hb B hB hF hprod
    simp only [B, prod_const, card_univ] at H
    refine H.trans_eq ?_
    rw [← Real.rpow_mul_natCast (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le]
    congr 1
    change 2*(m : ℝ)/(m+1) * (((d : ℝ)*((m : ℝ)+1)/((m : ℝ)*k*((d : ℝ)+1))) * k) =
      2*(d : ℝ)/(d+1)
    field_simp
  · haveI : IsEmpty A := not_nonempty_iff.mp hA
    haveI : Nonempty (Fin d) := ⟨⟨0,hm.trans_le hmd⟩⟩
    haveI : IsEmpty (Fin d → A) := inferInstance
    simp only [univ_eq_empty, sum_empty]
    exact Real.rpow_nonneg hM.le _


noncomputable def mixedRowSum {A : Type} [Fintype A] [DecidableEq A]
    {d m : ℕ} (b : (Fin d → A) → ℝ) (i : uniformSubsets d m) : ℝ :=
  ∑ x : (i.val → A), row (fun y : Fin d → A => fun j : i.val => y j) b x ^
    ((m : ℝ)/(m+1))

lemma mixedRowSum_nonneg {A : Type} [Fintype A] [DecidableEq A]
    {d m : ℕ} (b : (Fin d → A) → ℝ) (i : uniformSubsets d m) :
    0 ≤ mixedRowSum b i := by
  unfold mixedRowSum
  exact sum_nonneg fun x _ => Real.rpow_nonneg (row_nonneg _ _ _) _

/-- Exact product version of overlapping Blei, before taking the outer root. -/
theorem bleiOverlapPowered {A : Type} [Fintype A] [DecidableEq A] {d m : ℕ}
    (hm : 0 < m) (hmd : m ≤ d) (b : (Fin d → A) → ℝ) (hb : ∀ y, 0 ≤ b y) :
    (∑ y, b y ^ (2*(d : ℝ)/(d+1))) ≤
      ∏ i : uniformSubsets d m, (mixedRowSum b i) ^
        ((d : ℝ)*(m+1)/(m * Fintype.card (uniformSubsets d m) * (d+1))) := by
  classical
  have hm' : 0 < (m : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hm.trans_le hmd
  by_cases hz : ∀ y, b y = 0
  · simp only [hz, Real.zero_rpow (by positivity : (2*(d : ℝ)/(d+1)) ≠ 0), sum_const_zero]
    exact prod_nonneg fun i _ => Real.rpow_nonneg (mixedRowSum_nonneg b i) _
  · push Not at hz
    obtain ⟨y,hy⟩ := hz
    letI : Nonempty A := ⟨y ⟨0,hm.trans_le hmd⟩⟩
    let I := uniformSubsets d m
    let S (i : I) := i.val
    let k : ℝ := Fintype.card I
    have hk : 0 < k := by
      unfold k I
      rw [Fintype.card_finset_len, Fintype.card_fin]
      exact_mod_cast Nat.choose_pos hmd
    letI : Nonempty I := Fintype.card_pos_iff.mp (by unfold k at hk; exact_mod_cast hk)
    let t := (d : ℝ)/(m*k)
    let p (i : I) (y : Fin d → A) : S i → A := fun j => y j.val
    let f (i : I) (x : S i → A) := row (p i) b x ^ ((m : ℝ)/(m+1))
    have hf (i x) : 0 ≤ f i x := Real.rpow_nonneg (row_nonneg _ _ _) _
    have hB (i : I) : 0 < mixedRowSum b i := by
      unfold mixedRowSum
      apply sum_pos'
      · intro x _
        exact hf i x
      · exact ⟨p i y,mem_univ _, Real.rpow_pos_of_pos (row_pos _ _ _ hy) _⟩
    have ht : 0 ≤ t := by unfold t; positivity
    have hcov (j : Fin d) : (∑ i : I, if j ∈ S i then t else 0) = 1 := uniformSubsetCover d m hm hmd j
    have hprod := finnerProduct d S (fun _ => t) (fun _ => ht) f hf hcov
    exact bleiOverlap_of_fiberProduct (m : ℝ) (d : ℝ) hm' hd' p b hb
      (mixedRowSum b) hB (fun _ => le_rfl) hprod

/-- Lemma 3.4 in its geometric-mean form. The row is precisely the sum of
squares over the fibre over S; no disjointness of the m-subsets is assumed. -/
theorem bleiOverlapGeometric {A : Type} [Fintype A] [DecidableEq A] {d m : ℕ}
    (hm : 0 < m) (hmd : m ≤ d) (b : (Fin d → A) → ℝ) (hb : ∀ y, 0 ≤ b y) :
    (∑ y, b y ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      (∏ i : uniformSubsets d m, (mixedRowSum b i) ^ (2*(m : ℝ)/(m+1))⁻¹) ^
        (Fintype.card (uniformSubsets d m) : ℝ)⁻¹ := by
  classical
  let I := uniformSubsets d m
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    unfold k I
    rw [Fintype.card_finset_len, Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hmd
  have hm' : 0 < (m : ℝ) := by positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hm.trans_le hmd
  have H := Real.rpow_le_rpow
    (sum_nonneg fun y _ => Real.rpow_nonneg (hb y) _)
    (bleiOverlapPowered hm hmd b hb) (by positivity : 0 ≤ (2*(d : ℝ)/(d+1))⁻¹)
  refine H.trans_eq ?_
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (mixedRowSum_nonneg b i) _),
    ← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (mixedRowSum_nonneg b i) _)]
  apply prod_congr rfl
  intro i _
  rw [← Real.rpow_mul (mixedRowSum_nonneg b i), ← Real.rpow_mul (mixedRowSum_nonneg b i)]
  congr 1
  change (d : ℝ)*(m+1)/(m*k*(d+1)) * (2*(d : ℝ)/(d+1))⁻¹ =
    (2*(m : ℝ)/(m+1))⁻¹ * k⁻¹
  field_simp


#print axioms CyclicBH.finnerOneCoordinate
#print axioms CyclicBH.finnerNormalized
#print axioms CyclicBH.finnerProduct
#print axioms CyclicBH.uniformSubsetCover
#print axioms CyclicBH.uniformBlockBlei
#print axioms CyclicBH.bleiOverlapPowered
#print axioms CyclicBH.bleiOverlapGeometric
end CyclicBH
