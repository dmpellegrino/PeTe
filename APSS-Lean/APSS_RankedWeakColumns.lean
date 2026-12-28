import APSS_GridUniformNormalization
import APSS_GridTruncation
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

def weakLogWeight (μ : ℝ) : ℝ := Real.log (Real.exp 1 / μ)

theorem weakLogWeight_eq {μ : ℝ} (hμ : 0 < μ) :
    weakLogWeight μ = 1 - Real.log μ := by
  rw [weakLogWeight,Real.log_div (Real.exp_pos _).ne' hμ.ne',Real.log_exp]

theorem weakLogWeight_ge_one {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    1 ≤ weakLogWeight μ := by
  rw [weakLogWeight_eq hμ]
  linarith [Real.log_nonpos hμ.le hμ1]

theorem weakLogWeight_ratio {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    μ/ν = Real.exp (weakLogWeight ν-weakLogWeight μ) := by
  rw [weakLogWeight_eq hμ,weakLogWeight_eq hν,show 1-Real.log ν-(1-Real.log μ) = Real.log μ-Real.log ν by ring,
    Real.exp_sub,Real.exp_log hμ,Real.exp_log hν]

theorem weakLogWeight_upper {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r)
    (h : 1/(4*r^2) ≤ ν) :
    weakLogWeight ν ≤ Real.log (4*Real.exp 1) + 2*Real.log r := by
  have h4 : 0 < 4*r^2 := by positivity
  have H := Real.log_le_log (one_div_pos.mpr h4) h
  rw [Real.log_div one_ne_zero h4.ne',Real.log_one,Real.log_mul (by norm_num : (4:ℝ) ≠ 0)
    (pow_ne_zero _ hr.ne'),Real.log_pow] at H
  rw [weakLogWeight_eq hν,Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp]
  push_cast at H
  linarith

theorem weakRankedColumn_log_product {ν r b : ℝ} (hν : 0 < ν) (hr : 2 ≤ r)
    (hνr : 1/(4*r^2) ≤ ν) (hb : 0 ≤ b) (hbweak : b*Real.sqrt (Real.log r) ≤ 1) :
    b^2*weakLogWeight ν ≤ 2 + Real.log (4*Real.exp 1)/Real.log 2 := by
  have hlog : 0 < Real.log r := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog12 := Real.log_le_log (by norm_num : (0:ℝ)<2) hr
  have hsq : b^2*Real.log r ≤ 1 := by
    have H := pow_le_pow_left₀ (mul_nonneg hb (Real.sqrt_nonneg _)) hbweak 2
    rw [mul_pow,Real.sq_sqrt hlog.le] at H
    norm_num at H
    exact H
  have hb2 : b^2 ≤ 1/Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    exact (mul_le_mul_of_nonneg_left hlog12 (sq_nonneg b)).trans hsq
  have hC : 0 ≤ Real.log (4*Real.exp 1) := by
    apply Real.log_nonneg
    have H : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    linarith
  have H := mul_le_mul_of_nonneg_left (weakLogWeight_upper hν (by linarith : 0<r) hνr) (sq_nonneg b)
  have H2 := mul_le_mul_of_nonneg_right hb2 hC
  linarith [show b^2*(Real.log (4*Real.exp 1)+2*Real.log r) =
      b^2*Real.log (4*Real.exp 1)+2*(b^2*Real.log r) by ring,
    show (1/Real.log 2)*Real.log (4*Real.exp 1) = Real.log (4*Real.exp 1)/Real.log 2 by ring]

theorem weakLogWeight_blocks {μ ν a q t : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hq : (1/2:ℝ)*|a|^q*ν ≤ μ) (ht : (1/2:ℝ)*|a|^t*μ ≤ ν) :
    |a|^q ≤ 2*Real.exp (weakLogWeight ν-weakLogWeight μ) ∧
    |a|^t ≤ 2*Real.exp (weakLogWeight μ-weakLogWeight ν) := by
  rw [← weakLogWeight_ratio hμ hν,← weakLogWeight_ratio hν hμ]
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ hν]
    linarith
  · rw [← mul_div_assoc,le_div_iff₀ hμ]
    linarith

theorem weakLogWeight_sublevel_card {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    (hμ : ∀ i, 0<μ i) (hMass : ∑ i, μ i ≤ 1) (u : ℝ) :
    ((Finset.univ.filter fun i => weakLogWeight (μ i) < u).card : ℝ) ≤ Real.exp u := by
  classical
  let S := Finset.univ.filter fun i => weakLogWeight (μ i) < u
  have H (i : ι) (hi : i ∈ S) : Real.exp (1-u) ≤ μ i := by
    have HH := (Finset.mem_filter.mp hi).2
    rw [weakLogWeight_eq (hμ i)] at HH
    rw [← Real.exp_log (hμ i)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hsum : (S.card:ℝ)*Real.exp (1-u) ≤ 1 := by
    calc
      _ = ∑ i ∈ S, Real.exp (1-u) := by simp
      _ ≤ ∑ i ∈ S, μ i := Finset.sum_le_sum H
      _ ≤ ∑ i, μ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hμ i).le)
      _ ≤ 1 := hMass
  have hbound := (le_div_iff₀ (Real.exp_pos (1-u))).mpr hsum
  have E : 1/Real.exp (1-u) = Real.exp (u-1) := by rw [one_div,← Real.exp_neg]; congr 1; ring
  rw [E] at hbound
  exact hbound.trans (Real.exp_le_exp.mpr (by linarith))


theorem weakDyadic_ge_rank (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [show (0:ℝ) ≤ (k:ℝ) by positivity]

theorem weakDyadic_level {c : ℝ} (hc : 1 ≤ c) :
    ∃! k : ℕ, (2:ℝ)^k ≤ c ∧ c < 2*(2:ℝ)^k := by
  have H : ∃ k : ℕ, c < (2:ℝ)^k := by
    obtain ⟨k,hk⟩ := exists_nat_gt c
    exact ⟨k,hk.trans_le ((le_add_of_nonneg_right zero_le_one).trans (weakDyadic_ge_rank k))⟩
  let z := Nat.find H
  have hz : c < (2:ℝ)^z := Nat.find_spec H
  have hzpos : 0 < z := by
    by_contra! hn
    have E : z = 0 := by omega
    rw [E,pow_zero] at hz
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hzpos.ne'
  have hk1 : (2:ℝ)^k ≤ c := le_of_not_gt (Nat.find_min H (by change k < z; rw [hk]; omega))
  have hk2 : c < 2*(2:ℝ)^k := by rw [hk,pow_succ,mul_comm] at hz; exact hz
  refine ⟨k,⟨hk1,hk2⟩,?_⟩
  intro l hl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have HH : (2:ℝ)^(l+1) ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ,mul_comm] at HH
    linarith [hl.2]
  · have HH : (2:ℝ)^(k+1) ≤ (2:ℝ)^l := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ,mul_comm] at HH
    linarith [hl.1]

theorem weakExp_geometric_sum (M : ℕ) :
    (∑ k ∈ Finset.range M, Real.exp (-((k:ℝ)+1))) ≤ 1/(Real.exp 1-1) := by
  have hb : 0 < Real.exp 1-1 := by
    have H := Real.exp_lt_exp.mpr (by norm_num : (0:ℝ)<1)
    simpa using H
  apply (le_div_iff₀ hb).mpr
  have E (k : ℕ) : Real.exp (-((k:ℝ)+1))*(Real.exp 1-1) =
    Real.exp (-(k:ℝ))-Real.exp (-((k:ℝ)+1)) := by
    rw [mul_sub,mul_one,← Real.exp_add]
    congr 2
    ring
  rw [Finset.sum_mul]
  simp_rw [E]
  have EN (k : ℕ) : Real.exp (-((k:ℝ)+1)) = Real.exp (-((k+1:ℕ):ℝ)) := by push_cast; rfl
  simp_rw [EN]
  rw [Finset.sum_range_sub' (fun k => Real.exp (-(k:ℝ))) M]
  simp
  positivity

theorem weakDyadic_far_sum (M : ℕ) (u : ℝ) (hu : 0 < u) :
    (∑ k ∈ Finset.range M, if 1 < u*(2:ℝ)^k then Real.exp (-(u*(2:ℝ)^k)) else 0) ≤
      1/(Real.exp 1-1) := by
  induction M generalizing u with
  | zero =>
    simp
  | succ M ih =>
    by_cases h : 1 < u
    · calc
        _ ≤ ∑ k ∈ Finset.range (M+1), Real.exp (-((k:ℝ)+1)) := by
          apply Finset.sum_le_sum
          intro k _
          split_ifs with hk
          · apply Real.exp_le_exp.mpr
            have HH := mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ (2:ℝ)^k)
            linarith [weakDyadic_ge_rank k]
          · positivity
        _ ≤ _ := weakExp_geometric_sum _
    · rw [Finset.sum_range_succ']
      simp only [pow_zero,mul_one,if_neg h]
      have E (k : ℕ) : u*(2:ℝ)^(k+1) = (u*2)*(2:ℝ)^k := by rw [pow_succ]; ring
      simp_rw [E]
      simpa using ih (u*2) (by positivity)

theorem weakDyadic_W_sum (M : ℕ) :
    (∑ k ∈ Finset.range M, Real.exp (-(2*(2:ℝ)^k))) ≤ 1/(Real.exp 1-1) := by
  calc
    _ ≤ ∑ k ∈ Finset.range M, Real.exp (-((k:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro k _
      apply Real.exp_le_exp.mpr
      linarith [weakDyadic_ge_rank k,show 0 ≤ (2:ℝ)^k by positivity]
    _ ≤ _ := weakExp_geometric_sum M

/-- Ranking of column norms using the already certified rearrangement. -/
def weakRankValue {n : ℕ} (b : Fin n → ℝ) :=
  sSup (Set.range fun j : Fin n => gridMagnitude b j.val * Real.sqrt (Real.log ((j.val:ℝ)+2)))

theorem weakRankValue_test {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    gridMagnitude b j.val * Real.sqrt (Real.log ((j.val:ℝ)+2)) ≤ weakRankValue b :=
  le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self j)

theorem weakRank_rearrangement {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) :
    Antitone (fun j : Fin n => b (gridSort b j)) ∧
      ∀ j : Fin n, b (gridSort b j)*Real.sqrt (Real.log ((j.val:ℝ)+2)) ≤ weakRankValue b := by
  have E (j : Fin n) : gridMagnitude b j.val = b (gridSort b j) := by
    rw [gridMagnitude,dif_pos j.isLt,abs_of_nonneg (hb _)]
  constructor
  · intro i j hij
    change b (gridSort b j) ≤ b (gridSort b i)
    rw [← E i, ← E j]
    exact gridMagnitude_antitone b hij
  · intro j
    rw [← E j]
    exact weakRankValue_test b j

theorem weakNear_column_inv_sqrt {b c L C : ℝ} (hb : 0 ≤ b) (hL : 0 < L) (hc : L ≤ c)
    (h : b^2*c ≤ C) : b ≤ Real.sqrt C / Real.sqrt L := by
  have H : b^2*L ≤ C := (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans h
  have hC : 0 ≤ C := (mul_nonneg (sq_nonneg _) hL.le).trans H
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos hL)).mpr
  have HH := Real.sqrt_le_sqrt H
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonneg hb] at HH
  exact HH

theorem weakNear_dimension_log {m n : ℕ} {L : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hM : (m:ℝ) ≤ Real.exp (16*L)) (hN : (n:ℝ) ≤ Real.exp (2*L)) :
    Real.log (2*Real.exp 1*(m:ℝ)*(n:ℝ)) ≤ Real.log (2*Real.exp 1)+18*L := by
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 := Real.log_le_log hmp hM
  have h2 := Real.log_le_log hnp hN
  rw [Real.log_exp] at h1 h2
  rw [Real.log_mul (by positivity) hnp.ne',Real.log_mul (by positivity) hmp.ne']
  linarith
#print axioms weakLogWeight_eq
#print axioms weakLogWeight_ge_one
#print axioms weakLogWeight_ratio
#print axioms weakLogWeight_upper
#print axioms weakRankedColumn_log_product
#print axioms weakLogWeight_blocks
#print axioms weakLogWeight_sublevel_card
#print axioms weakDyadic_ge_rank
#print axioms weakDyadic_level
#print axioms weakExp_geometric_sum
#print axioms weakDyadic_far_sum
#print axioms weakDyadic_W_sum
#print axioms weakRankValue_test
#print axioms weakRank_rearrangement
#print axioms weakNear_column_inv_sqrt
#print axioms weakNear_dimension_log
end
end APSS
