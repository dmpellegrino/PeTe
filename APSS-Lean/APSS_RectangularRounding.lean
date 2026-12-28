import APSS_RectangularBridge
import APSS_NetGrid
import APSS_MatrixHomogeneity
import APSS_GridExpectation

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Rounding on the support of any finite input vector. The mesh of width
1/(4 N²) has error at most 1/(4 N) in every Lᵃ norm for a ≥ 1. -/
theorem rectangle_exists_mesh {n : ℕ} (J : Finset (Fin n)) {N a : ℝ}
    (hN : 0 < N) (hcard : (J.card : ℝ) ≤ N) (ha : 1 ≤ a)
    (x : Fin n → ℝ) (hx : ∑ j, |x j|^a ≤ 1)
    (hsupp : ∀ j ∉ J, x j = 0) :
    ∃ k : Fin n → ℤ,
      (∀ j ∉ J, k j = 0) ∧
      (∀ j, |(k j : ℝ)/(4*N^2)| ≤ |x j|) ∧
      (∑ j, |(k j : ℝ)/(4*N^2)|^a) ≤ 1 ∧
      (∑ j, |x j-(k j : ℝ)/(4*N^2)|^a)^(1/a) ≤ 1/(4*N) := by
  let D : ℝ := 4*N^2
  have hD : 0 < D := by dsimp [D]; positivity
  have ha0 : 0 < a := by linarith
  choose k hk hd using fun j => exists_round_towards_zero D hD (x j)
  have hk0 (j : Fin n) (hj : j ∉ J) : k j = 0 := by
    have hh := hk j
    rw [hsupp j hj,abs_zero] at hh
    have H := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    have H' : (k j : ℝ) = 0 := (div_eq_zero_iff.mp H).resolve_right hD.ne'
    exact_mod_cast H'
  refine ⟨k,hk0,hk,(Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (abs_nonneg _) (hk j) ha0.le).trans hx,?_⟩
  let e := fun j => |x j-(k j : ℝ)/D|
  change (∑ j, (e j)^a)^(1/a) ≤ 1/(4*N)
  have H := matrix_sum_power_le Finset.univ e a ha (fun j => abs_nonneg _)
  have H' := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ j, (e j)^a) H
    (by positivity : 0 ≤ 1/a)
  rw [←Real.rpow_mul (show 0 ≤ ∑ j, e j by positivity),mul_one_div_cancel ha0.ne',Real.rpow_one] at H'
  apply H'.trans
  have HJ : ∑ j, e j = ∑ j ∈ J, e j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ J)
    intro j _ hj
    simp [e,hsupp j hj,hk0 j hj]
  rw [HJ]
  calc
    _ ≤ ∑ _j ∈ J, 1/D := Finset.sum_le_sum fun j _ => hd j
    _ = (J.card:ℝ)/D := by simp [div_eq_mul_inv,nsmul_eq_mul]
    _ ≤ N/D := div_le_div_of_nonneg_right hcard hD.le
    _ = 1/(4*N) := by dsimp [D]; field_simp

theorem rectangleSquareOutput_mono {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) {b : ℝ} (hb : 0 < b)
    (u x : Fin n → ℝ) (h : ∀ j, |u j| ≤ |x j|) :
    rectangleSquareOutput b C I u ≤ rectangleSquareOutput b C I x := by
  unfold rectangleSquareOutput
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (gridRowSquare_mono C u x h i) hb.le) (by positivity)

theorem rectangleOutput_le_full {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (e : Fin n → ℝ) :
    rectangleOutput b M I e ≤ matrixOperator a b M*(∑ j, |e j|^a)^(1/a) := by
  have H : (∑ i ∈ I, |∑ j, M i j*e j|^b) ≤
      (matrixOperator a b M)^b*(∑ j, |e j|^a)^(b/a) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans (matrixOperator_global ha hb M e)
  have H' := Real.rpow_le_rpow (by positivity) H (by positivity : 0 ≤ 1/b)
  change rectangleOutput b M I e ≤ _
  unfold rectangleOutput
  rw [Real.mul_rpow (Real.rpow_nonneg (matrixOperator_nonneg ha hb M) _) (by positivity),
      ←Real.rpow_mul (matrixOperator_nonneg ha hb M),mul_one_div_cancel hb.ne',Real.rpow_one,
      ←Real.rpow_mul (by positivity),show b/a*(1/b)=1/a by field_simp] at H'
  exact H'

theorem rectangleOutput_triangle {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) {b : ℝ} (hb : 1 ≤ b) (x u : Fin n → ℝ) :
    rectangleOutput b M I x ≤ rectangleOutput b M I u+rectangleOutput b M I (fun j=>x j-u j) := by
  let f := fun i => ∑ j, M i j*u j
  let g := fun i => ∑ j, M i j*(x j-u j)
  have H := Real.Lp_add_le I (f := f) (g := g) hb
  have he (i : Fin m) : ∑ j, M i j*x j = f i+g i := by
    dsimp [f,g]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    ring
  unfold rectangleOutput
  simp_rw [he]
  exact H

/-- Derive the local continuum estimate required in rectangular assembly
from the same estimate on quantized, supported vectors. -/
theorem rectangle_local_from_mesh {m n : ℕ} (M C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) {N a b γ R : ℝ}
    (hN : 0 < N) (hcard : (J.card : ℝ) ≤ N) (ha : 1 ≤ a) (hb : 1 ≤ b) (hγ : 0 ≤ γ)
    (hM : ∀ i ∈ I, ∀ j ∉ J, M i j = 0) 
    (hmesh : ∀ k : Fin n → ℤ, (∀ j ∉ J, k j = 0) →
      (∑ j, |(k j : ℝ)/(4*N^2)|^a) ≤ 1 →
      rectangleOutput b M I (fun j => (k j : ℝ)/(4*N^2)) ≤
        γ*rectangleSquareOutput b C I (fun j => (k j : ℝ)/(4*N^2)) + R)
    (x : Fin n → ℝ) (hx : ∑ j, |x j|^a ≤ 1) :
    rectangleOutput b M I x ≤ γ*rectangleSquareOutput b C I x+R+matrixOperator a b M/(4*N) := by
  classical
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let x' : Fin n → ℝ := fun j => if j ∈ J then x j else 0
  have hmono (j : Fin n) : |x' j| ≤ |x j| := by by_cases hj : j∈J <;> simp [x',hj]
  have hx' : (∑ j, |x' j|^a) ≤ 1 := (Finset.sum_le_sum fun j _ =>
    Real.rpow_le_rpow (abs_nonneg _) (hmono j) ha0.le).trans hx
  obtain ⟨k,hks, hku, hkball,hkerr⟩ := rectangle_exists_mesh J hN hcard ha x' hx'
      (fun j hj => by simp [x',hj])
  let u := fun j => (k j : ℝ)/(4*N^2)
  have hsame : rectangleOutput b M I x = rectangleOutput b M I x' := by
    unfold rectangleOutput
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j∈J <;> simp [x',hj,hM i hi j]
  rw [hsame]
  calc
    _ ≤ rectangleOutput b M I u+rectangleOutput b M I (fun j=>x' j-u j) :=
      rectangleOutput_triangle M I hb x' u
    _ ≤ (γ*rectangleSquareOutput b C I u+R)+ matrixOperator a b M*(∑ j, |x' j-u j|^a)^(1/a) :=
      add_le_add (hmesh k hks hkball) (rectangleOutput_le_full M I ha0 hb0 _)
    _ ≤ (γ*rectangleSquareOutput b C I x+R)+ matrixOperator a b M*(1/(4*N)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (rectangleSquareOutput_mono C I hb0 u x
        (fun j=> (hku j).trans (hmono j))) hγ) le_rfl)
        (mul_le_mul_of_nonneg_left hkerr (matrixOperator_nonneg ha0 hb0 M))
    _ = _ := by ring

#print axioms rectangle_exists_mesh
#print axioms rectangleSquareOutput_mono
#print axioms rectangleOutput_le_full
#print axioms rectangleOutput_triangle
#print axioms rectangle_local_from_mesh
end
end APSS
