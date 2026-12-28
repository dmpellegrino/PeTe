import FarmerJohnson.CKMedian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring

/-! Discrete layer-cake for finite vertex sets; exact manuscript power
increments and their geometric summability. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V]

def powerIncrement (p : ℝ) (k : ℕ) : ℝ :=
  Real.rpow ((k+1:ℕ):ℝ) p - Real.rpow (k:ℝ) p

theorem powerIncrement_nonneg (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    0 ≤ powerIncrement p k := by
  unfold powerIncrement
  exact sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ k) hp)

theorem powerIncrement_geom_summable (p q : ℝ) (hp : 0 ≤ p) (hq : 1 < q) :
    Summable (fun k : ℕ => powerIncrement p k * (q^k)⁻¹) := by
  let m : ℕ := ⌈p⌉₊
  let r : ℝ := q⁻¹
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hr]
    exact inv_lt_one_of_one_lt₀ hq
  have hs : Summable (fun k : ℕ => (k:ℝ)^m*r^k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hr1
  have hs' : Summable (fun k : ℕ => ((k+1:ℕ):ℝ)^m*r^(k+1)) :=
    (summable_nat_add_iff 1).mpr hs
  have hs'' : Summable (fun k : ℕ => ((k+1:ℕ):ℝ)^m*r^k) := by
    convert hs'.mul_left r⁻¹ using 1
    ext k
    rw [pow_succ]
    field_simp
    ring
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (powerIncrement_nonneg p hp k) (by positivity))
    _ hs''
  intro k
  have H : powerIncrement p k ≤ ((k+1:ℕ):ℝ)^m := by
    unfold powerIncrement
    apply (sub_le_self _ (Real.rpow_nonneg (by positivity) p)).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_ceil p)
  simpa [r,inv_pow] using mul_le_mul_of_nonneg_right H (show 0 ≤ (q^k)⁻¹ by positivity)

theorem pointwise_discrete_layer_cake (t p : ℝ) (ht : 0 ≤ t) (hp : 0 < p)
    (M : ℕ) (hM : t ≤ M) :
    Real.rpow t p ≤ ∑ k ∈ Finset.range M, if (k:ℝ) < t then powerIncrement p k else 0 := by
  let n : ℕ := ⌈t⌉₊
  have hn : t ≤ n := Nat.le_ceil t
  have hnM : n ≤ M := Nat.ceil_le.mpr hM
  have H : (∑ k ∈ Finset.range n, powerIncrement p k) = Real.rpow (n:ℝ) p := by
    unfold powerIncrement
    rw [Finset.sum_range_sub (fun k : ℕ => Real.rpow (k:ℝ) p)]
    simp [Real.zero_rpow hp.ne']
  have H' : (∑ k ∈ Finset.range n, powerIncrement p k) ≤
      ∑ k ∈ Finset.range M, if (k:ℝ) < t then powerIncrement p k else 0 := by
    calc
      (∑ k ∈ Finset.range n, powerIncrement p k) =
          ∑ k ∈ Finset.range n, if (k:ℝ) < t then powerIncrement p k else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (Nat.lt_ceil.mp (Finset.mem_range.mp hk))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hnM))
        (fun k _ _ => by split_ifs; exact powerIncrement_nonneg p hp.le k; norm_num)
  rw [H] at H'
  exact (Real.rpow_le_rpow ht hn hp.le).trans H'

/-- Actual finite layer-cake bound from the geometric tail, for the
uniform measure. No limit or integration hypothesis is needed. -/
theorem finite_tail_moment [Nonempty V] (g : V → ℝ) (a δ p q : ℝ)
    (hδ : 0 < δ) (hp : 0 < p) (hq : 1 < q)
    (htail : ∀ k, ((absTail g a δ k).card:ℝ)/(Fintype.card V:ℝ) ≤ (q^k)⁻¹) :
    (∑ v, Real.rpow |g v-a| p)/(Fintype.card V:ℝ) ≤
      Real.rpow δ p * (∑' k : ℕ, powerIncrement p k * (q^k)⁻¹) := by
  classical
  let t (v : V) := |g v-a|/δ
  let M : ℕ := ⌈∑ v, t v⌉₊
  let N : ℝ := Fintype.card V
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have ht (v : V) : 0 ≤ t v := div_nonneg (abs_nonneg _) hδ.le
  have hM (v : V) : t v ≤ M :=
    (Finset.single_le_sum (f := t) (fun w _ => ht w) (Finset.mem_univ v)).trans (Nat.le_ceil _)
  have hscale (v : V) : Real.rpow |g v-a| p = Real.rpow δ p * Real.rpow (t v) p := by
    change |g v-a| ^ p = δ ^ p * (t v) ^ p
    rw [← Real.mul_rpow hδ.le (ht v)]
    congr 1
    dsimp [t]
    field_simp
  have hsum : (∑ v, Real.rpow (t v) p) ≤
      ∑ k ∈ Finset.range M, powerIncrement p k * ((absTail g a δ k).card:ℝ) := by
    calc
      (∑ v, Real.rpow (t v) p) ≤
          ∑ v, ∑ k ∈ Finset.range M, if (k:ℝ) < t v then powerIncrement p k else 0 :=
        Finset.sum_le_sum (fun v _ => pointwise_discrete_layer_cake _ _ (ht v) hp M (hM v))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        have he (v : V) : (k:ℝ) < t v ↔ v ∈ absTail g a δ k := by
          rw [mem_absTail]
          exact lt_div_iff₀ hδ
        simp_rw [he]
        rw [← Finset.sum_filter]
        simp [absTail,mul_comm]
  have hterm (k : ℕ) : powerIncrement p k * ((absTail g a δ k).card:ℝ) ≤
      N * (powerIncrement p k * (q^k)⁻¹) := by
    have H := (div_le_iff₀ hN).mp (htail k)
    have HH := mul_le_mul_of_nonneg_left H (powerIncrement_nonneg p hp.le k)
    convert HH using 1; ring
  have H : (∑ v, Real.rpow (t v) p) ≤ N * ∑' k : ℕ, powerIncrement p k * (q^k)⁻¹ := calc
    _ ≤ _ := hsum
    _ ≤ ∑ k ∈ Finset.range M, N*(powerIncrement p k * (q^k)⁻¹) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = N * ∑ k ∈ Finset.range M, powerIncrement p k * (q^k)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((powerIncrement_geom_summable p q hp.le hq).sum_le_tsum _
        (fun k _ => mul_nonneg (powerIncrement_nonneg p hp.le k) (by positivity))) hN.le
  simp_rw [hscale,← Finset.mul_sum]
  apply (div_le_iff₀ hN).mpr
  have HH := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hδ.le p)
  calc
    δ ^ p * (∑ v, (t v)^p) ≤ δ ^ p * (N * ∑' k : ℕ, powerIncrement p k * (q^k)⁻¹) := HH
    _ = δ ^ p * (∑' k : ℕ, powerIncrement p k * (q^k)⁻¹) * N := by rw [mul_comm N, ← mul_assoc]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.powerIncrement_nonneg
#print axioms FarmerJohnson.CK.powerIncrement_geom_summable
#print axioms FarmerJohnson.CK.pointwise_discrete_layer_cake
#print axioms FarmerJohnson.CK.finite_tail_moment
