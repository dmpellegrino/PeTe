module
public import APSS_Thresholds
import all APSS_Thresholds
public import APSS_RademacherTypeSmall
public import Mathlib.Data.Fintype.EquivFin

public section
open scoped BigOperators NNReal
namespace APSS

/-- The coordinate-maxima estimate and the threshold lemma of V68 in the
range 1 ≤ q < p ≤ 2. The operator norm hypothesis is written directly in
power-sum form. The thresholds below are their q-th powers. -/
theorem matrix_thresholds_small_at_N {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q : ℝ) (hq : 1 ≤ q) (hqp : q < p) (hp2 : p ≤ 2)
    (hV : ∀ x : Fin n → ℝ,
      (∑ i, |∑ j, A i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p))
    (N : ℕ) (hstop : (N : ℝ)^(q/p) < (N : ℝ)/4) :
    ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧
        (∑ i, (t i)^q) ≤ (N : ℝ)^(q/p) ∧
        ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
          (∑ i, max (|∑ j, A i j*x j|^q-(t i)^q) 0) ≤ 1/4 := by
  classical
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := lt_trans hq0 hqp
  let X := {x : Fin n → ℝ // (∑ j, |x j|^p) ≤ 1}
  let w : X → Fin m → ℝ≥0 := fun x i =>
    ⟨|∑ j, A i j*x.val j|^q, Real.rpow_nonneg (abs_nonneg _) _⟩
  have hB (s : Finset X) : (∑ i, weightMax w s i) ≤ 1*(s.card : ℝ)^(q/p) := by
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
    have htype : radMean s.card f ≤ (s.card : ℝ) := by
      refine (rad_lp_type_small x hp0 hp2).trans ?_
      calc
        _ ≤ ∑ _k : Fin s.card, (1:ℝ) :=
          Finset.sum_le_sum fun k _ => (e.symm k).val.property
        _ = _ := by simp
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
      _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_rpow (radMean_nonneg f hf) htype (by positivity)
  have hbN : 1*(N : ℝ)^(q/p) < (N : ℝ)*(1/4) := by simpa only [one_mul, div_eq_mul_inv] using hstop
  obtain ⟨u,hu,hus,hut⟩ := greedy_thresholds w (fun j => 1*(j : ℝ)^(q/p)) (1/4)
    (by norm_num) N hbN (fun a b hab => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hab) (by positivity)) (by norm_num)) hB
  let t : Fin m → ℝ := fun i => (u i)^(1/q)
  have ht (i : Fin m) : (t i)^q = u i := by
    rw [← Real.rpow_mul (hu i), one_div_mul_cancel hq0.ne',Real.rpow_one]
  refine ⟨t,fun i => Real.rpow_nonneg (hu i) _,?_,?_⟩
  · simpa only [ht,one_mul] using hus
  · intro v hv
    simp only [ht]
    change (∑ i, max ((w ⟨v,hv⟩ i : ℝ)-u i) 0) ≤ 1/4
    exact hut (⟨v,hv⟩ : X)

theorem matrix_thresholds_small {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q : ℝ) (hq : 1 ≤ q) (hqp : q < p) (hp2 : p ≤ 2)
    (hV : ∀ x : Fin n → ℝ,
      (∑ i, |∑ j, A i j*x j|^q) ≤ (∑ j, |x j|^p)^(q/p)) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ)^(q/p) < (N : ℝ)/4 ∧
      ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧
        (∑ i, (t i)^q) ≤ (N : ℝ)^(q/p) ∧
        ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
          (∑ i, max (|∑ j, A i j*x j|^q-(t i)^q) 0) ≤ 1/4 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨N,hN,hs⟩ := sublinear_stopping_index 1 (q/p) (1/4)
    (by norm_num) (by positivity) ((div_lt_iff₀ hp0).2 (by simpa using hqp)) (by norm_num)
  have hs' : (N : ℝ)^(q/p) < (N : ℝ)/4 := by simpa only [one_mul,div_eq_mul_inv] using hs
  exact ⟨N,hN,hs',matrix_thresholds_small_at_N A p q hq hqp hp2 hV N hs'⟩

#print axioms matrix_thresholds_small_at_N
#print axioms matrix_thresholds_small
end APSS
