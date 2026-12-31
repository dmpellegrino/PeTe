import APSS_RademacherTypeSmall
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Set Filter
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- At most one summand is nonzero. -/
theorem pitt_abs_rpow_sum_disjoint {ι : Type*} [Fintype ι] (a : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (hd : ∀ k l, k ≠ l → a k = 0 ∨ a l = 0) :
    |∑ k, a k|^r = ∑ k, |a k|^r := by
  classical
  by_cases h : ∃ k, a k ≠ 0
  · obtain ⟨k,hk⟩ := h
    have hzero (l : ι) (hl : l ≠ k) : a l = 0 := (hd l k hl).resolve_right hk
    rw [Finset.sum_eq_single k (fun l _ h => hzero l h) (fun h=>False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single k (fun l _ h=>by simp [hzero l h,Real.zero_rpow hr.ne'])
      (fun h=>False.elim (h (Finset.mem_univ _)))]
  · push Not at h
    simp [h,Real.zero_rpow hr.ne']

/-- Signed sums of vectors with disjoint support have exact additive lp powers. -/
theorem pitt_lp_signed_disjoint_norm {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (x : Fin n → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))
    (hd : ∀ i k l, k ≠ l → x k i = 0 ∨ x l i = 0)
    (σ : Fin n → Bool) :
    ‖∑ k, radSign (σ k) • x k‖^p = ∑ k, ‖x k‖^p := by
  classical
  have hp0 : 0 < p := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [hpr]
  have hs (k : Fin n) : Summable (fun i=>|x k i|^p) := by
    simpa only [Real.norm_eq_abs,hpr] using (lp.memℓp (x k)).summable hp'
  have hnorm (z : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) :
      ‖z‖^p = ∑' i, |z i|^p := by
    simpa only [Real.norm_eq_abs,hpr] using lp.norm_rpow_eq_tsum hp' z
  rw [hnorm]
  simp_rw [hnorm]
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have E (i : ℕ) : |∑ k : Fin n, radSign (σ k)*x k i|^p = ∑ k : Fin n, |x k i|^p := by
    rw [pitt_abs_rpow_sum_disjoint _ hp0 (fun k l h=>by
      rcases hd i k l h with H|H <;> simp [H])]
    apply Finset.sum_congr rfl
    intro k _
    have hsign : |radSign (σ k)| = 1 := by cases σ k <;> norm_num [radSign]
    rw [abs_mul,hsign,one_mul]
  simp_rw [E]
  rw [Summable.tsum_finsetSum (fun k _=>hs k)]

/-- Every finite disjoint block family has a uniform estimate. The lower
bound comes from Rademacher averaging; no cancellation or off-block error
assumptions are necessary. -/
theorem pitt_finite_block_estimate {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
    {n : ℕ} (x : Fin n → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))
    (hx : ∀ k, ‖x k‖ ≤ 1)
    (hd : ∀ i k l, k ≠ l → x k i = 0 ∨ x l i = 0)
    (S : Fin n → Finset ℕ) (hS : ∀ k l, k ≠ l → Disjoint (S k) (S l)) :
    (∑ k : Fin n, ∑ i ∈ S k, |T (x k) i|^q) ≤ ‖T‖^q * (n:ℝ)^(q/p) := by
  classical
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq' : 0 < (ENNReal.ofReal q).toReal := by rwa [hqr]
  let X (σ : Fin n → Bool) := ∑ k : Fin n, radSign (σ k) • x k
  have hn (σ : Fin n → Bool) : ‖X σ‖^p ≤ (n:ℝ) := by
    dsimp [X]
    rw [pitt_lp_signed_disjoint_norm hp x hd σ]
    calc
      _ ≤ ∑ k : Fin n, (1:ℝ) := Finset.sum_le_sum (fun k _=>by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg (x k)) (hx k) hp0.le)
      _ = _ := by simp
  have hcoord (σ : Fin n → Bool) (i : ℕ) : T (X σ) i = ∑ k : Fin n, radSign (σ k) * T (x k) i := by
    dsimp [X]
    rw [map_sum]
    simp only [map_smul, lp.coeFn_sum, Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  have hsum (σ : Fin n → Bool) :
      (∑ k : Fin n, ∑ i ∈ S k, |T (X σ) i|^q) ≤ ‖T‖^q*(n:ℝ)^(q/p) := by
    have hs : Summable (fun i=>|T (X σ) i|^q) := by
      simpa only [Real.norm_eq_abs,hqr] using (lp.memℓp (T (X σ))).summable hq'
    have hnorm : ‖T (X σ)‖^q = ∑' i, |T (X σ) i|^q := by
      simpa only [Real.norm_eq_abs,hqr] using lp.norm_rpow_eq_tsum hq' (T (X σ))
    have hdis : ∀ k ∈ (Finset.univ : Finset (Fin n)), ∀ l ∈ (Finset.univ : Finset (Fin n)),
        k ≠ l → Disjoint (S k) (S l) := fun k _ l _ h=>hS k l h
    calc
      _ = ∑ i ∈ Finset.univ.biUnion S, |T (X σ) i|^q := by
        rw [Finset.sum_biUnion hdis]
      _ ≤ ‖T (X σ)‖^q := by rw [hnorm]; exact hs.sum_le_tsum _ (fun _ _=>by positivity)
      _ ≤ ‖T‖^q * ‖X σ‖^q := by
        rw [← Real.mul_rpow (norm_nonneg T) (norm_nonneg (X σ))]
        exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) hq0.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have H := Real.rpow_le_rpow (by positivity : 0 ≤ ‖X σ‖^p) (hn σ) (by positivity : 0 ≤ q/p)
        rwa [← Real.rpow_mul (norm_nonneg _),show p*(q/p)=q by field_simp] at H
  have hmean : radMean n (fun σ=>∑ k : Fin n, ∑ i ∈ S k, |T (X σ) i|^q) ≤
      ‖T‖^q*(n:ℝ)^(q/p) := by
    have H := radMean_mono hsum
    rwa [radMean_const] at H
  rw [radMean_sum] at hmean
  have E (k : Fin n) : radMean n (fun σ=>∑ i ∈ S k, |T (X σ) i|^q) =
      ∑ i ∈ S k, radMean n (fun σ=>|T (X σ) i|^q) := by
    unfold radMean
    rw [Finset.sum_comm,Finset.sum_div]
  simp_rw [E] at hmean
  refine le_trans ?_ hmean
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro i _
  simp_rw [hcoord]
  exact rad_coordinate_lower n (fun k=>T (x k) i) k q hq

/-- This is the obstruction needed in Pitt's classical gliding-hump argument. -/
theorem pitt_disjoint_blocks_impossible {p q δ : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
    (hδ : 0 < δ) (x : ℕ → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))
    (hx : ∀ k, ‖x k‖ ≤ 1)
    (hd : ∀ i k l, k ≠ l → x k i = 0 ∨ x l i = 0)
    (S : ℕ → Finset ℕ) (hS : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    (hlower : ∀ k, δ ≤ ∑ i ∈ S k, |T (x k) i|^q) : False := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have H (n : ℕ) : (n:ℝ)*δ ≤ ‖T‖^q*(n:ℝ)^(q/p) := by
    have Hn := pitt_finite_block_estimate hq hqp T (fun k : Fin n=>x k) (fun k=>hx k)
      (fun i k l h=>hd i k l (fun e=>h (Fin.ext e))) (fun k=>S k)
      (fun k l h=>hS k l (fun e=>h (Fin.ext e)))
    calc
      _ = ∑ _k : Fin n, δ := by simp
      _ ≤ _ := le_trans (Finset.sum_le_sum (fun k _=>hlower (k:ℕ))) Hn
  have ha : 0 < 1-q/p := by
    have := (div_lt_one hp0).mpr hqp
    linarith
  have Hb (n : ℕ) (hn : 0 < n) : (n:ℝ)^(1-q/p) ≤ ‖T‖^q/δ := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    rw [Real.rpow_sub hn',Real.rpow_one]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hn' (q/p)) hδ).mpr (H n)
  have ht : Tendsto (fun n : ℕ=>(n:ℝ)^(1-q/p)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_atTop.1 ht) (‖T‖^q/δ+1))
  have hN' := hN (N+1) (Nat.le_succ _)
  have Hb' := Hb (N+1) (by omega)
  linarith

#print axioms pitt_lp_signed_disjoint_norm
#print axioms pitt_finite_block_estimate
#print axioms pitt_disjoint_blocks_impossible
end
end APSS
