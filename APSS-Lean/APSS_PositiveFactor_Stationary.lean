module
public import APSS_PositiveFactor
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public section
open scoped BigOperators Topology
open Filter
namespace APSS

/-- Equality of derivatives in the coordinate perturbation argument. -/
theorem positive_stationarity_coordinate {ι : Type*} [Fintype ι]
    (β y : ι → ℝ) (x a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : ∀ i, 0 < y i) (hn : ∑ i, y i^b = 1)
    (hlocal : ∀ᶠ t : ℝ in 𝓝 0, (∑ i, (y i+t*β i)^b) ≤ (1-x^a+(x+t)^a)^(b/a)) :
    ∑ i, β i*y i^(b-1) = x^(a-1) := by
  let F : ℝ → ℝ := fun t => ∑ i, (y i + t*β i)^b
  let G : ℝ → ℝ := fun t => (1-x^a+(x+t)^a)^(b/a)
  have hf (i : ι) : HasDerivAt (fun t : ℝ => (y i+t*β i)^b) (β i*b*y i^(b-1)) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).mul_const (β i)).const_add (y i)
    have H' := H.rpow_const (p := b) (Or.inl (by simpa using (hy i).ne'))
    simpa using H'
  have hF : HasDerivAt F (∑ i, β i*b*y i^(b-1)) 0 :=
    HasDerivAt.fun_sum (fun i _ => hf i)
  have h₀ := (((hasDerivAt_id (0:ℝ)).const_add x).rpow_const (p := a)
    (Or.inl (by simpa using hx.ne'))).const_add (1-x^a)
  have hG' := h₀.rpow_const (p := b/a) (Or.inl (by simp))
  have hG : HasDerivAt G (b*x^(a-1)) 0 := by
    convert hG' using 1 <;> simp [G]
    field_simp [ha.ne']
  have hM : IsLocalMax (fun t => F t-G t) 0 := by
    show ∀ᶠ t in 𝓝 0, F t-G t ≤ F 0-G 0
    have he : F 0-G 0 = 0 := by simp [F,G,hn]
    rw [he]
    exact hlocal.mono (fun _ ht => sub_nonpos.mpr ht)
  have hEq := hM.hasDerivAt_eq_zero (hF.sub hG)
  have he : (∑ i, β i*b*y i^(b-1)) = b*(∑ i, β i*y i^(b-1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hEq
  exact mul_left_cancel₀ hb.ne' (sub_eq_zero.mp hEq)

/-- Stationarity follows from the normalized global power bound, provided
the normalized extremizing vector is strictly positive. -/
theorem positive_stationarity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (hxn : ∑ j, x j^a = 1) (hyn : ∑ i, y i^b = 1)
    (hBx : ∀ i, ∑ j, B i j*x j = y i)
    (hbound : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
      (∑ i, (∑ j, B i j*w j)^b) ≤ (∑ j, w j^a)^(b/a)) :
    ∀ j, ∑ i, B i j*y i^(b-1) = x j^(a-1) := by
  classical
  intro j
  apply positive_stationarity_coordinate (fun i => B i j) y (x j) a b ha hb (hx j) hy hyn
  have ht : ∀ᶠ t : ℝ in 𝓝 0, -x j < t :=
    Ioi_mem_nhds (by linarith [hx j])
  filter_upwards [ht] with t ht
  let w : κ → ℝ := fun k => x k + (if k=j then t else 0)
  have hw (k : κ) : 0 ≤ w k := by
    dsimp [w]
    by_cases h : k = j
    · subst k
      simp
      linarith
    · simpa [h] using (hx k).le
  have h₁ (i : ι) : (∑ k, B i k*w k) = y i + t*B i j := by
    calc
      _ = ∑ k, (B i k*x k + if k=j then t*B i j else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k=j
        · subst k; simp [w]; ring
        · simp [w,h]
      _ = _ := by rw [Finset.sum_add_distrib, hBx]; simp
  have h₂ : (∑ k, w k^a) = 1-x j^a+(x j+t)^a := by
    calc
      _ = ∑ k, (x k^a + if k=j then (x j+t)^a-x j^a else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k=j
        · subst k; simp [w]
        · simp [w,h]
      _ = _ := by rw [Finset.sum_add_distrib,hxn]; simp; ring
  simpa only [h₁,h₂] using hbound w hw


/-- The multiplier inequality from a positive normalized extremizing vector,
with stationarity proved instead of assumed. -/
theorem positive_matrix_power_of_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B Z : ι → κ → ℝ) (x w : κ → ℝ) (y : ι → ℝ) (a v b c : ℝ)
    (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c) (hh : v.HolderTriple a c)
    (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (hBx : ∀ i, ∑ j, B i j*x j = y i) (hxn : ∑ j, x j^a = 1)
    (hn : ∑ i, y i^b = 1)
    (hbound : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
      (∑ i, (∑ j, B i j*w j)^b) ≤ (∑ j, w j^a)^(b/a)) :
    (∑ i, |∑ j, B i j * Z i j * w j|^b) ≤
      (∑ i, ∑ j, B i j*x j*y i^(b-1)*|Z i j|^v)^(b/v) *
      (∑ j, |w j|^a)^(b/a) :=
  positive_matrix_power B Z x w y a v b c hb hc hbc hh hB hx hy hBx hn
    (positive_stationarity B x y a b hh.right_pos hb hx hy hxn hn hBx hbound)

#print axioms positive_matrix_power_of_bound
#print axioms positive_stationarity
#print axioms positive_stationarity_coordinate
end APSS
