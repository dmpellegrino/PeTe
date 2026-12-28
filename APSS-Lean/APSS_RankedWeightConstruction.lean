import APSS_RankedFarComplete

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The inverse-square seed is dominated by a telescoping sequence. -/
theorem rankedWeight_seed_sum (n : ℕ) :
    (∑ i : Fin n, 1/((i.val:ℝ)+2)^2) ≤ 1 := by
  rw [Finset.sum_fin_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range n, (1/((i:ℝ)+1) - 1/((i:ℝ)+2)) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_range.mp hi, dite_true]
      have hi0 : (0:ℝ) ≤ i := by positivity
      field_simp
      nlinarith
    _ = 1-1/((n:ℝ)+1) := by
      rw [show (∑ i ∈ Finset.range n, (1/((i:ℝ)+1)-1/((i:ℝ)+2))) =
        ∑ i ∈ Finset.range n, ((fun k : ℕ => 1/((k:ℝ)+1)) i -
          (fun k : ℕ => 1/((k:ℝ)+1)) (i+1)) by
            apply Finset.sum_congr rfl
            intro i _
            push_cast
            ring]
      rw [Finset.sum_range_sub']
      norm_num
    _ ≤ 1 := sub_le_self _ (by positivity)

/-- The individual terms of the positive Neumann series, including the
initial quarter of the seed and the factor one half at every step. -/
def rankedWeight_term {m n : ℕ} (P : Fin m → Fin n → ℝ)
    (Q : Fin n → Fin m → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) :
    ℕ → (Fin m → ℝ) × (Fin n → ℝ)
  | 0 => (fun i => a i/4,fun j => b j/4)
  | k+1 => (fun i => (1/2:ℝ)*∑ j, P i j*(rankedWeight_term P Q a b k).2 j,
            fun j => (1/2:ℝ)*∑ i, Q j i*(rankedWeight_term P Q a b k).1 i)

/-- Positivity and geometric contraction of the mass of every series term. -/
theorem rankedWeight_term_mass {m n : ℕ} (P : Fin m → Fin n → ℝ)
    (Q : Fin n → Fin m → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ j i, 0 ≤ Q j i)
    (hPs : ∀ j, (∑ i, P i j) ≤ 1) (hQs : ∀ i, (∑ j, Q j i) ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (has : ∑ i, a i ≤ 1) (hbs : ∑ j, b j ≤ 1) (k : ℕ) :
    let w := rankedWeight_term P Q a b k
    (∀ i, 0 ≤ w.1 i) ∧ (∀ j, 0 ≤ w.2 j) ∧
      (∑ i, w.1 i)+(∑ j, w.2 j) ≤ (1/2:ℝ)*(1/2:ℝ)^k := by
  induction k with
  | zero =>
    simp only [rankedWeight_term,pow_zero,mul_one]
    refine ⟨fun i => div_nonneg (ha i) (by norm_num),fun j => div_nonneg (hb j) (by norm_num),?_⟩
    simp_rw [← Finset.sum_div]
    linarith
  | succ k ih =>
    obtain ⟨hu,hv,hm⟩ := ih
    let w := rankedWeight_term P Q a b k
    change (∀ i, 0 ≤ w.1 i) at hu
    change (∀ j, 0 ≤ w.2 j) at hv
    change (∑ i, w.1 i)+(∑ j, w.2 j) ≤ _ at hm
    simp only [rankedWeight_term]
    refine ⟨fun i => mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hv j)),
      fun j => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (hQ j i) (hu i)),?_⟩
    change (∑ i, (1/2:ℝ)*∑ j, P i j*w.2 j)+(∑ j, (1/2:ℝ)*∑ i, Q j i*w.1 i) ≤ _
    have H {l r : ℕ} (F : Fin l → Fin r → ℝ) (z : Fin r → ℝ)
        (hz : ∀ j, 0 ≤ z j) (hF : ∀ j, (∑ i, F i j) ≤ 1) :
        (∑ i, ∑ j, F i j*z j) ≤ ∑ j, z j := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_mul]
      simpa using mul_le_mul_of_nonneg_right (hF j) (hz j)
    have HP := H P w.2 hv hPs
    have HQ := H Q w.1 hu hQs
    simp only [← Finset.mul_sum,pow_succ]
    linarith

/-- Actual positive Neumann-series weights satisfying the two mutual
half-weight inequalities, with total mass bounded by one. -/
theorem rankedWeight_construct {m n : ℕ} (P : Fin m → Fin n → ℝ)
    (Q : Fin n → Fin m → ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ j i, 0 ≤ Q j i)
    (hPs : ∀ j, (∑ i, P i j) ≤ 1) (hQs : ∀ i, (∑ j, Q j i) ≤ 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (has : ∑ i, a i ≤ 1) (hbs : ∑ j, b j ≤ 1) :
    ∃ μ : Fin m → ℝ, ∃ ν : Fin n → ℝ,
      (∀ i, 0 < μ i) ∧ (∀ j, 0 < ν j) ∧
      (∑ i, μ i)+(∑ j, ν j) ≤ 1 ∧
      (∀ i, a i/4 ≤ μ i) ∧ (∀ j, b j/4 ≤ ν j) ∧
      (∀ i j, (1/2:ℝ)*P i j*ν j ≤ μ i) ∧
      (∀ i j, (1/2:ℝ)*Q j i*μ i ≤ ν j) := by
  let w := rankedWeight_term P Q a b
  let g := fun k : ℕ => (1/2:ℝ)*(1/2:ℝ)^k
  have hh (k : ℕ) := rankedWeight_term_mass P Q a b hP hQ hPs hQs
    (fun i => (ha i).le) (fun j => (hb j).le) has hbs k
  have hu (k i) : 0 ≤ (w k).1 i := (hh k).1 i
  have hv (k j) : 0 ≤ (w k).2 j := (hh k).2.1 j
  have hm (k) : (∑ i,(w k).1 i)+(∑ j,(w k).2 j) ≤ g k := (hh k).2.2
  have hg : Summable g := summable_geometric_two.mul_left _
  have hsu (i) : Summable (fun k => (w k).1 i) := by
    apply Summable.of_nonneg_of_le (fun k => hu k i) _ hg
    intro k
    have H : (w k).1 i ≤ ∑ i, (w k).1 i := Finset.single_le_sum (fun j _ => hu k j) (Finset.mem_univ i)
    have H0 : 0 ≤ ∑ j, (w k).2 j := Finset.sum_nonneg fun j _ => hv k j
    linarith [hm k]
  have hsv (j) : Summable (fun k => (w k).2 j) := by
    apply Summable.of_nonneg_of_le (fun k => hv k j) _ hg
    intro k
    have H : (w k).2 j ≤ ∑ j, (w k).2 j := Finset.single_le_sum (fun i _ => hv k i) (Finset.mem_univ j)
    have H0 : 0 ≤ ∑ i, (w k).1 i := Finset.sum_nonneg fun i _ => hu k i
    linarith [hm k]
  let μ := fun i => ∑' k, (w k).1 i
  let ν := fun j => ∑' k, (w k).2 j
  have hμa (i) : a i/4 ≤ μ i := (hsu i).le_tsum 0 (fun k _ => hu k i)
  have hνb (j) : b j/4 ≤ ν j := (hsv j).le_tsum 0 (fun k _ => hv k j)
  have hsμ (i) : 0 < μ i := (div_pos (ha i) (by norm_num) : 0<a i/4).trans_le (hμa i)
  have hsν (j) : 0 < ν j := (div_pos (hb j) (by norm_num) : 0<b j/4).trans_le (hνb j)
  refine ⟨μ,ν,hsμ,hsν,?_,hμa,hνb,?_,?_⟩
  · have H1 := Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hsu i)
    have H2 := Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => hsv j)
    have H3 := (summable_sum (s := Finset.univ) (fun i _ => hsu i)).tsum_add
      (summable_sum (s := Finset.univ) (fun j _ => hsv j))
    dsimp [μ,ν]
    rw [← H1,← H2,← H3]
    refine (Summable.tsum_le_tsum hm ((summable_sum (s := Finset.univ) (fun i _ => hsu i)).add
      (summable_sum (s := Finset.univ) (fun j _ => hsv j))) hg).trans ?_
    dsimp [g]
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · intro i j
    unfold μ ν
    rw [← tsum_mul_left,(hsu i).tsum_eq_zero_add]
    have hS : Summable (fun k => (w (k+1)).1 i) := (summable_nat_add_iff 1).2 (hsu i)
    have H := Summable.tsum_le_tsum (fun k : ℕ => show (1/2:ℝ)*P i j*(w k).2 j ≤ (w (k+1)).1 i from by
      change (1/2:ℝ)*P i j*(w k).2 j ≤ (1/2:ℝ)*∑ l, P i l*(w k).2 l
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => mul_nonneg (hP i l) (hv k l)) (Finset.mem_univ j)) (by norm_num))
      ((hsv j).mul_left _) hS
    exact H.trans (le_add_of_nonneg_left (hu 0 i))
  · intro i j
    unfold μ ν
    rw [← tsum_mul_left,(hsv j).tsum_eq_zero_add]
    have hS : Summable (fun k => (w (k+1)).2 j) := (summable_nat_add_iff 1).2 (hsv j)
    have H := Summable.tsum_le_tsum (fun k : ℕ => show (1/2:ℝ)*Q j i*(w k).1 i ≤ (w (k+1)).2 j from by
      change (1/2:ℝ)*Q j i*(w k).1 i ≤ (1/2:ℝ)*∑ l, Q j l*(w k).1 l
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => mul_nonneg (hQ j l) (hu k l)) (Finset.mem_univ i)) (by norm_num))
      ((hsu i).mul_left _) hS
    exact H.trans (le_add_of_nonneg_left (hv 0 j))

/-- The manuscript's concrete weights, including inverse-square seed bounds. -/
theorem rankedWeight_manuscript {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {q t : ℝ} (hcol : ∀ j, (∑ i, |A i j|^q) ≤ 1) (hrow : ∀ i, (∑ j, |A i j|^t) ≤ 1) :
    ∃ μ : Fin m → ℝ, ∃ ν : Fin n → ℝ,
      (∀ i, 0 < μ i) ∧ (∀ j, 0 < ν j) ∧
      (∑ i, μ i)+(∑ j, ν j) ≤ 1 ∧
      (∀ i, 1/(4*((i.val:ℝ)+2)^2) ≤ μ i) ∧
      (∀ j, 1/(4*((j.val:ℝ)+2)^2) ≤ ν j) ∧
      (∀ i j, (1/2:ℝ)*|A i j|^q*ν j ≤ μ i) ∧
      (∀ i j, (1/2:ℝ)*|A i j|^t*μ i ≤ ν j) := by
  obtain ⟨μ,ν,hμ,hν,hm,ha,hb,hp,hq⟩ := rankedWeight_construct
    (fun i j => |A i j|^q) (fun j i => |A i j|^t)
    (fun i => 1/((i.val:ℝ)+2)^2) (fun j => 1/((j.val:ℝ)+2)^2)
    (fun i j => Real.rpow_nonneg (abs_nonneg _) _) (fun j i => Real.rpow_nonneg (abs_nonneg _) _)
    hcol hrow (fun i => by positivity) (fun j => by positivity)
    (rankedWeight_seed_sum m) (rankedWeight_seed_sum n)
  refine ⟨μ,ν,hμ,hν,hm,?_,?_,hp,hq⟩
  · intro i
    simpa [div_eq_mul_inv,mul_comm] using ha i
  · intro j
    simpa [div_eq_mul_inv,mul_comm] using hb j

#print axioms rankedWeight_seed_sum
#print axioms rankedWeight_term_mass
#print axioms rankedWeight_construct
#print axioms rankedWeight_manuscript
end
end APSS
