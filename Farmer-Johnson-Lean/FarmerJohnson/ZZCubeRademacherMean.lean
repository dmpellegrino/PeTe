import FarmerJohnson.CubeRademacher

/-! Exact finite Rademacher counts and the first-moment recurrence,
using the actual uniform counting distribution on the Boolean cube. -/

noncomputable section
open scoped BigOperators
namespace FarmerJohnson.CubeInvariant

def intSign (b : Bool) : ℤ := if b then 1 else -1

def intSum {n : ℕ} (v : Cube (Fin n)) : ℤ := ∑ i, intSign (v i)

def posSet {n : ℕ} (v : Cube (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = true

def posEquiv (n : ℕ) : Cube (Fin n) ≃ Finset (Fin n) where
  toFun := posSet
  invFun := fun a i => decide (i ∈ a)
  left_inv := by
    intro v
    funext i
    cases hv : v i <;> simp [posSet, hv]
  right_inv := by
    intro a
    ext i
    simp [posSet]

theorem intSum_eq_card {n : ℕ} (v : Cube (Fin n)) :
    intSum v = 2*((posSet v).card:ℤ)-(n:ℤ) := by
  unfold intSum
  calc
    _ = ∑ i, (2*(if v i=true then (1:ℤ) else 0)-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      cases hv : v i <;> norm_num [intSign,hv]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [posSet]

def zeroCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Cube (Fin n) => intSum v=0)).card

theorem zeroCount_even (m : ℕ) : zeroCount (2*m) = (2*m).choose m := by
  classical
  let E := posEquiv (2*m)
  have hmap : (Finset.univ.filter (fun v : Cube (Fin (2*m)) => intSum v=0)).map E.toEmbedding =
      (Finset.univ : Finset (Fin (2*m))).powersetCard m := by
    ext a
    rw [Finset.mem_map, Finset.mem_powersetCard]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v,hv,hva⟩
      have hCard : (posSet v).card = m := by rw [intSum_eq_card] at hv; omega
      change posSet v = a at hva
      simpa [hva] using hCard
    · intro ha
      refine ⟨E.symm a, ?_, E.apply_symm_apply a⟩
      have hE : posSet (E.symm a) = a := E.apply_symm_apply a
      rw [intSum_eq_card, hE, ha]
      omega
  unfold zeroCount
  rw [← Finset.card_map E.toEmbedding, hmap, Finset.card_powersetCard]
  simp

theorem zeroCount_odd (m : ℕ) : zeroCount (2*m+1) = 0 := by
  unfold zeroCount
  apply Finset.card_eq_zero.mpr
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
  intro hz
  rw [intSum_eq_card] at hz
  omega

theorem intSum_cons {n : ℕ} (b : Bool) (v : Cube (Fin n)) :
    intSum (Fin.cons b v) = intSign b + intSum v := by
  unfold intSum
  rw [Fin.sum_univ_succ]
  simp

/-- Uniform first absolute moment, normalized by the exact cube size. -/
def absMean (n : ℕ) : ℝ :=
  ((2:ℝ)^n)⁻¹ * ∑ v : Cube (Fin n), |(intSum v:ℝ)|

theorem abs_shift_int (x : ℤ) :
    |(x:ℝ)+1| + |(x:ℝ)-1| = 2*|(x:ℝ)| + 2*(if x=0 then 1 else 0) := by
  by_cases h0 : x=0
  · simp [h0]
    norm_num
  · by_cases hp : 0 < x
    · have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ (x:ℝ)+1),
        abs_of_nonneg (by linarith : 0 ≤ (x:ℝ)-1),
        abs_of_nonneg (by linarith : 0 ≤ (x:ℝ)), if_neg h0]
      ring
    · have hx : (x:ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith : (x:ℝ)+1 ≤ 0),
        abs_of_nonpos (by linarith : (x:ℝ)-1 ≤ 0),
        abs_of_nonpos (by linarith : (x:ℝ) ≤ 0), if_neg h0]
      ring

theorem absSum_succ (n : ℕ) :
    (∑ v : Cube (Fin (n+1)), |(intSum v:ℝ)|) =
      2*(∑ v : Cube (Fin n), |(intSum v:ℝ)|) + 2*(zeroCount n:ℝ) := by
  let E := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have hsum : (∑ v : Cube (Fin (n+1)), |(intSum v:ℝ)|) =
      ∑ v : Cube (Fin n), (|(intSum v:ℝ)+1|+|(intSum v:ℝ)-1|) := by
    calc
      _ = ∑ x : Bool × Cube (Fin n), |(intSum (E x):ℝ)| :=
        (Equiv.sum_comp E (fun v => |(intSum v:ℝ)|)).symm
      _ = ∑ v : Cube (Fin n), ∑ b : Bool, |(intSum (E (b,v)):ℝ)| := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Fintype.sum_bool]
        change |(intSum (Fin.cons true v):ℝ)| + |(intSum (Fin.cons false v):ℝ)| = _
        rw [intSum_cons, intSum_cons]
        simp [intSign, Int.cast_add, add_comm, sub_eq_add_neg]
  rw [hsum]
  simp_rw [abs_shift_int]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, zeroCount]

theorem absMean_succ (n : ℕ) :
    absMean (n+1) = absMean n + (zeroCount n:ℝ)/(2:ℝ)^n := by
  unfold absMean
  rw [absSum_succ, pow_succ]
  field_simp
  ring


theorem absMean_zero : absMean 0 = 0 := by simp [absMean,intSum]

theorem centralMean_add (m : ℕ) :
    centralMean (m+1) = centralMean m + ((2*m).choose m : ℝ)/(4:ℝ)^m := by
  by_cases hm : m=0
  · subst m
    norm_num [centralMean]
  · have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    rw [centralMean_step m (by omega)]
    unfold centralMean
    field_simp
    ring

theorem absMean_even (m : ℕ) : absMean (2*m) = centralMean m := by
  induction m with
  | zero => simp [absMean_zero,centralMean]
  | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by omega, absMean_succ, zeroCount_odd]
      simp only [Nat.cast_zero,zero_div,add_zero]
      rw [absMean_succ, zeroCount_even, ih, pow_mul]
      norm_num only [show (2:ℝ)^2=4 by norm_num]
      exact (centralMean_add m).symm

theorem absMean_odd (m : ℕ) : absMean (2*m+1) = centralMean (m+1) := by
  have h := absMean_succ (2*m+1)
  rw [zeroCount_odd] at h
  simp only [Nat.cast_zero,zero_div,add_zero] at h
  rw [← h, show 2*m+1+1 = 2*(m+1) by omega, absMean_even]

theorem absMean_nonneg (n : ℕ) : 0 ≤ absMean n := by
  unfold absMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The exact sharp Rademacher first moment lower bound for every
finite cube dimension, including dimension zero. -/
theorem absMean_ge_sqrt (n : ℕ) : Real.sqrt ((n:ℝ)/2) ≤ absMean n := by
  have hsq : (n:ℝ)/2 ≤ (absMean n)^2 := by
    by_cases he : n % 2 = 0
    · have hn : n = 2*(n/2) := by omega
      obtain ⟨m,rfl⟩ := (show ∃ m, n=2*m from ⟨n/2,hn⟩)
      rw [absMean_even]
      by_cases hm : m=0
      · subst m; norm_num [centralMean]
      · have h := centralMean_sq_ge m (by omega)
        push_cast
        linarith
    · have hn : n = 2*(n/2)+1 := by omega
      obtain ⟨m,rfl⟩ := (show ∃ m, n=2*m+1 from ⟨n/2,hn⟩)
      rw [absMean_odd]
      have h := centralMean_sq_ge (m+1) (by omega)
      push_cast at *
      linarith
  simpa only [Real.sqrt_sq (absMean_nonneg n)] using Real.sqrt_le_sqrt hsq

theorem cast_intSum {n : ℕ} (v : Cube (Fin n)) :
    (intSum v:ℝ) = ∑ i, sign (v i) := by
  unfold intSum
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  cases hv : v i <;> norm_num [sign,intSign,hv]

theorem rademacher_mean_bound (n : ℕ) :
    Real.sqrt ((n:ℝ)/2) ≤ ((2:ℝ)^n)⁻¹ * ∑ v : Cube (Fin n), |∑ i, sign (v i)| := by
  have h := absMean_ge_sqrt n
  unfold absMean at h
  simpa only [cast_intSum] using h

end FarmerJohnson.CubeInvariant
end

#print axioms FarmerJohnson.CubeInvariant.zeroCount_even
#print axioms FarmerJohnson.CubeInvariant.zeroCount_odd
#print axioms FarmerJohnson.CubeInvariant.absSum_succ
#print axioms FarmerJohnson.CubeInvariant.absMean_succ

#print axioms FarmerJohnson.CubeInvariant.absMean_even
#print axioms FarmerJohnson.CubeInvariant.absMean_odd
#print axioms FarmerJohnson.CubeInvariant.absMean_ge_sqrt
#print axioms FarmerJohnson.CubeInvariant.rademacher_mean_bound
