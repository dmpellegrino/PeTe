module
public import APSS_Thresholds
import all APSS_Thresholds
public import APSS_RademacherTypeLarge
public import Mathlib.Data.Fintype.EquivFin

public section
open scoped BigOperators NNReal
namespace APSS

/-- The coordinate-maxima estimate and threshold lemma of V68 in the
range 1 ≤ q < 2 ≤ p. The operator norm hypothesis is written directly in
power-sum form. The thresholds below are their q-th powers. -/
theorem matrix_thresholds_large_at_N {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q : ℝ) (hq : 1 ≤ q) (hq2 : q < 2) (hp2 : 2 ≤ p)
    (k : ℕ) (hk : p ≤ k)
    (hV : ∀ x : Fin n → ℝ,
      (∑ i, |∑ j, A i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p))
    (N : ℕ) (hstop : (2*(k.factorial : ℝ)*Real.exp (1/2))^(q/p)*(N : ℝ)^(q/2) < (N : ℝ)/4) :
    ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧
        (∑ i, (t i)^q) ≤ (2*(k.factorial : ℝ)*Real.exp (1/2))^(q/p)*(N : ℝ)^(q/2) ∧
        ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
          (∑ i, max (|∑ j, A i j*x j|^q-(t i)^q) 0) ≤ 1/4 := by
  classical
  have hq0 : 0 < q := by linarith
  have hqp : q < p := lt_of_lt_of_le hq2 hp2
  have hp0 : 0 < p := lt_trans hq0 hqp
  let C : ℝ := 2*(k.factorial : ℝ)*Real.exp (1/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let X := {x : Fin n → ℝ // (∑ j, |x j|^p) ≤ 1}
  let w : X → Fin m → ℝ≥0 := fun x i =>
    ⟨|∑ j, A i j*x.val j|^q, Real.rpow_nonneg (abs_nonneg _) _⟩
  have hB (s : Finset X) : (∑ i, weightMax w s i) ≤ C^(q/p)*(s.card : ℝ)^(q/2) := by
    let e : s ≃ Fin s.card := s.equivFin
    let x : Fin s.card → Fin n → ℝ := fun k => (e.symm k).val.val
    let b : Fin s.card → Fin m → ℝ := fun k i => ∑ j, A i j*x k j
    let f (σ : Fin s.card → Bool) := ∑ j, |∑ k, radSign (σ k)*x k j|^p
    have hf (σ : Fin s.card → Bool) : 0 ≤ f σ :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
    have hrow (i : Fin m) :
        weightMax w s i ≤ radMean s.card (fun σ => |∑ k, radSign (σ k)*b k i|^q) := by
      let R := radMean s.card (fun σ => |∑ k, radSign (σ k)*b k i|^q)
      have hR : 0 ≤ R := radMean_nonneg _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      change ((s.sup (fun z => w z i) : ℝ≥0) : ℝ) ≤ R
      have hs : s.sup (fun z => w z i) ≤ (⟨R,hR⟩ : ℝ≥0) := by
        apply Finset.sup_le
        intro z hz
        let j := e ⟨z,hz⟩
        have hj := rad_coordinate_lower s.card (fun k => b k i) j q hq
        have heq : x j = z.val := by simp [x,j]
        apply NNReal.coe_le_coe.mp
        change |∑ l, A i l*z.val l|^q ≤ R
        simpa only [b, heq] using hj
      exact NNReal.coe_le_coe.mpr hs
    have he (σ : Fin s.card → Bool) (i : Fin m) :
        (∑ k, radSign (σ k)*b k i) = ∑ j, A i j*(∑ k, radSign (σ k)*x k j) := by
      simp only [b, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hoperator (σ : Fin s.card → Bool) :
        (∑ i, |∑ k, radSign (σ k)*b k i|^q) ≤ (f σ)^(q/p) := by
      simp_rw [he]
      exact hV (fun j => ∑ k, radSign (σ k)*x k j)
    have htype : radMean s.card f ≤ C*(s.card : ℝ)^(p/2) :=
      rad_lp_power_large x p hp2 k hk (fun j => (e.symm j).val.property)
    have hpow : radMean s.card (fun σ => (f σ)^(q/p)) ≤
        (radMean s.card f)^(q/p) := by
      have hh := radMean_moment_le f hf (div_pos hq0 hp0)
        (show q/p ≤ 1 from (div_le_iff₀ hp0).2 (by simpa using hqp.le))
      simpa only [Real.rpow_one, div_one] using hh
    calc
      _ ≤ ∑ i, radMean s.card (fun σ => |∑ k, radSign (σ k)*b k i|^q) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = radMean s.card (fun σ => ∑ i, |∑ k, radSign (σ k)*b k i|^q) :=
        (radMean_sum _).symm
      _ ≤ radMean s.card (fun σ => (f σ)^(q/p)) := radMean_mono hoperator
      _ ≤ (radMean s.card f)^(q/p) := hpow
      _ ≤ (C*(s.card : ℝ)^(p/2))^(q/p) :=
        Real.rpow_le_rpow (radMean_nonneg f hf) htype (by positivity)
      _ = _ := by
        rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity : 0 ≤ (s.card : ℝ))]
        have he' : (p/2)*(q/p) = q/2 := by field_simp
        rw [he']
  have hbN : C^(q/p)*(N : ℝ)^(q/2) < (N : ℝ)*(1/4) := by simpa only [C, div_eq_mul_inv, one_mul] using hstop
  obtain ⟨u,hu,hus,hut⟩ := greedy_thresholds w (fun j => C^(q/p)*(j : ℝ)^(q/2)) (1/4)
    (by norm_num) N hbN (fun a b hab => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) (by positivity)) (Real.rpow_nonneg hC _)) hB
  let t : Fin m → ℝ := fun i => (u i)^(1/q)
  have ht (i : Fin m) : (t i)^q = u i := by
    rw [← Real.rpow_mul (hu i), one_div_mul_cancel hq0.ne',Real.rpow_one]
  refine ⟨t,fun i => Real.rpow_nonneg (hu i) _,?_,?_⟩
  · simpa only [ht,C] using hus
  · intro v hv
    simp only [ht]
    change (∑ i, max ((w ⟨v,hv⟩ i : ℝ)-u i) 0) ≤ 1/4
    exact hut (⟨v,hv⟩ : X)

theorem matrix_thresholds_large {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q : ℝ) (hq : 1 ≤ q) (hq2 : q < 2) (hp2 : 2 ≤ p)
    (k : ℕ) (hk : p ≤ k)
    (hV : ∀ x : Fin n → ℝ,
      (∑ i, |∑ j, A i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p)) :
    ∃ N : ℕ, 0 < N ∧ (2*(k.factorial : ℝ)*Real.exp (1/2))^(q/p)*(N : ℝ)^(q/2) < (N : ℝ)/4 ∧
      ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧
        (∑ i, (t i)^q) ≤ (2*(k.factorial : ℝ)*Real.exp (1/2))^(q/p)*(N : ℝ)^(q/2) ∧
        ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
          (∑ i, max (|∑ j, A i j*x j|^q-(t i)^q) 0) ≤ 1/4 := by
  let C : ℝ := 2*(k.factorial : ℝ)*Real.exp (1/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N,hN,hs⟩ := sublinear_stopping_index (C^(q/p)) (q/2) (1/4)
    (Real.rpow_nonneg hC _) (by positivity) (by linarith) (by norm_num)
  have hs' : C^(q/p)*(N : ℝ)^(q/2) < (N : ℝ)/4 := by simpa only [div_eq_mul_inv, one_mul] using hs
  exact ⟨N,hN,hs',matrix_thresholds_large_at_N A p q hq hq2 hp2 k hk hV N hs'⟩

#print axioms matrix_thresholds_large_at_N
#print axioms matrix_thresholds_large
end APSS
