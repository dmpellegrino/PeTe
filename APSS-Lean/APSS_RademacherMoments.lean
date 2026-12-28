module
public import APSS_ConvexContraction
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

public section
open scoped BigOperators
namespace APSS

def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Splitting the sum over signs at its final coordinate; the same finite
sign decomposition used by FoML, expressed via Mathlib's tuple equivalence. -/
theorem rad_sum_succ (n : ℕ) (F : (Fin (n+1) → Bool) → ℝ) :
    (∑ σ, F σ) = ∑ τ : Fin n → Bool, (F (Fin.snoc τ true) + F (Fin.snoc τ false)) := by
  calc
    (∑ σ, F σ) = ∑ p : Bool × (Fin n → Bool), F (Fin.snoc p.2 p.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) _ _
        (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Finset.sum_add_distrib, add_comm]

/-- Finite-class contraction for all monotone convex functions, with
coordinate-dependent Lipschitz constants. No cardinality constants lost. -/
theorem finite_convex_rademacher_contraction {H : Type*} [Fintype H] [Nonempty H]
    (n : ℕ) (a : H → Fin n → ℝ) (φ : Fin n → ℝ → ℝ)
    (L : Fin n → ℝ) (c : H → ℝ) (G : ℝ → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hφ0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ L i * |u-v|)
    (hG : ConvexOn ℝ Set.univ G) (hmono : Monotone G) :
    (∑ σ : Fin n → Bool, G (⨆ h, c h + ∑ i, radSign (σ i) * φ i (a h i))) ≤
      ∑ σ : Fin n → Bool, G (⨆ h, c h + ∑ i, radSign (σ i) * (L i * a h i)) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    let a₀ : H → Fin n → ℝ := fun h i => a h i.castSucc
    let φ₀ : Fin n → ℝ → ℝ := fun i => φ i.castSucc
    let L₀ : Fin n → ℝ := fun i => L i.castSucc
    let x : H → ℝ := fun h => a h (Fin.last n)
    let l : ℝ := L (Fin.last n)
    let P : (Fin n → Bool) → H → ℝ :=
      fun τ h => ∑ i, radSign (τ i) * φ₀ i (a₀ h i)
    let Q : (Fin n → Bool) → H → ℝ :=
      fun τ h => ∑ i, radSign (τ i) * (L₀ i * a₀ h i)
    have hp := ih a₀ φ₀ L₀ (fun h => c h + l*x h)
      (fun i => hL i.castSucc) (fun i => hφ0 i.castSucc)
      (fun i u v => hφ i.castSucc u v)
    have hm := ih a₀ φ₀ L₀ (fun h => c h - l*x h)
      (fun i => hL i.castSucc) (fun i => hφ0 i.castSucc)
      (fun i u v => hφ i.castSucc u v)
    have hmid :
      (∑ τ : Fin n → Bool,
        (G (⨆ h, c h + P τ h + φ (Fin.last n) (x h)) +
         G (⨆ h, c h + P τ h - φ (Fin.last n) (x h)))) ≤
      ∑ τ : Fin n → Bool,
        (G (⨆ h, c h + P τ h + l*x h) +
         G (⨆ h, c h + P τ h - l*x h)) := by
      apply Finset.sum_le_sum
      intro τ _
      exact convex_two_sup_contraction (fun h => c h + P τ h) x
        (φ (Fin.last n)) G (hL (Fin.last n)) (hφ0 (Fin.last n))
        (hφ (Fin.last n)) hG hmono
    have hmid2 :
      (∑ τ : Fin n → Bool,
        (G (⨆ h, c h + P τ h + l*x h) +
         G (⨆ h, c h + P τ h - l*x h))) ≤
      ∑ τ : Fin n → Bool,
        (G (⨆ h, c h + Q τ h + l*x h) +
         G (⨆ h, c h + Q τ h - l*x h)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      apply add_le_add
      · simpa only [P, Q, add_assoc, add_left_comm, add_comm] using hp
      · simpa only [P, Q, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm
    rw [rad_sum_succ n, rad_sum_succ n]
    simpa only [P, Q, a₀, φ₀, L₀, x, l, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, radSign, if_true, if_false,
      Bool.false_eq_true, one_mul, neg_one_mul, sub_eq_add_neg, add_assoc]
      using hmid.trans hmid2

/-- Convex increasing positive-part power, for all real moments p ≥ 1. -/
theorem positivePart_rpow_convex (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (max x 0)^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hx : 0 ≤ max x 0 := le_max_right _ _
  have hy : 0 ≤ max y 0 := le_max_right _ _
  have hle : max (a*x+b*y) 0 ≤ a*max x 0+b*max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  apply (Real.rpow_le_rpow (le_max_right _ _) hle (by linarith : 0 ≤ p)).trans
  exact (convexOn_rpow hp).2 hx hy ha hb hab

/-- The finite-class moment version of the manuscript's contraction estimate,
with powers of the nonnegative one-sided supremum. -/
theorem finite_rademacher_power_contraction {H : Type*} [Fintype H] [Nonempty H]
    (n : ℕ) (a : H → Fin n → ℝ) (φ : Fin n → ℝ → ℝ) (L : Fin n → ℝ)
    (p : ℝ) (hp : 1 ≤ p)
    (hL : ∀ i, 0 ≤ L i) (hφ0 : ∀ i, φ i 0 = 0)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ L i * |u-v|)
    (hzero : ∃ h, ∀ i, a h i = 0) :
    (∑ σ : Fin n → Bool, (⨆ h, ∑ i, radSign (σ i) * φ i (a h i))^p) ≤
      ∑ σ : Fin n → Bool, (⨆ h, ∑ i, radSign (σ i) * (L i * a h i))^p := by
  obtain ⟨h0, hh0⟩ := hzero
  have hnon₁ (σ : Fin n → Bool) :
      0 ≤ ⨆ h, ∑ i, radSign (σ i) * φ i (a h i) := by
    have h := le_ciSup (Set.finite_range (fun h => ∑ i, radSign (σ i) * φ i (a h i))).bddAbove h0
    simpa [hh0, hφ0] using h
  have hnon₂ (σ : Fin n → Bool) :
      0 ≤ ⨆ h, ∑ i, radSign (σ i) * (L i * a h i) := by
    have h := le_ciSup (Set.finite_range (fun h => ∑ i, radSign (σ i) * (L i * a h i))).bddAbove h0
    simpa [hh0] using h
  have hm : Monotone (fun x : ℝ => (max x 0)^p) :=
    fun x y hxy => Real.rpow_le_rpow (le_max_right _ _) (max_le_max hxy le_rfl) (by linarith)
  have h := finite_convex_rademacher_contraction n a φ L (fun _ => 0)
    (fun x => (max x 0)^p) hL hφ0 hφ (positivePart_rpow_convex p hp) hm
  simpa only [zero_add, max_eq_left (hnon₁ _), max_eq_left (hnon₂ _)] using h

#print axioms rad_sum_succ
#print axioms finite_convex_rademacher_contraction
#print axioms positivePart_rpow_convex
#print axioms finite_rademacher_power_contraction
end APSS
