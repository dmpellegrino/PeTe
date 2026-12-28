import RosWeightedGaussTransferFourier
open Finset
namespace RosWeighted
noncomputable section

def oscSquare (t x : ℝ) : ℝ := 2*(1-Real.cos (t*x))/t^2

theorem oscSquare_nonneg (t x : ℝ) : 0 ≤ oscSquare t x :=
  div_nonneg (by linarith [Real.cos_le_one (t*x)]) (sq_nonneg _)

theorem oscSquare_le (t x : ℝ) : oscSquare t x ≤ 4/t^2 := by
  unfold oscSquare
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t*x)]) (sq_nonneg _)

theorem oscSquare_error (t x R : ℝ) (ht : 0 < t) (hR : 0 ≤ R)
    (hx : |x| ≤ R) (htR : t*R ≤ 1) :
    |oscSquare t x - x^2| ≤ t^2*R^4 := by
  have htx : |t*x| ≤ 1 := by
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hx ht.le).trans htR
  have hc := Real.cos_bound htx
  have h1 : |oscSquare t x - x^2| = (2/t^2)*|Real.cos (t*x) - (1-(t*x)^2/2)| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2/t^2),← abs_mul]
    rw [← abs_neg]
    congr 1
    unfold oscSquare
    field_simp
    ring
  rw [h1]
  calc
    _ ≤ 2/t^2*(|t*x|^4*(5/96)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ 2/t^2*((t*R)^4*(5/96)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [abs_mul,abs_of_pos ht]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hx ht.le) _
    _ ≤ _ := by
      have he : 2/t^2*((t*R)^4*(5/96)) = (5/48)*(t^2*R^4) := by field_simp; ring
      rw [he]
      nlinarith [show 0 ≤ t^2*R^4 by positivity]

def oscRadial {J E : Type} [Fintype J] (d : J → E → ℝ) (t : ℝ) (z : E) :=
  ∑ j, oscSquare t (d j z)

theorem oscRadial_nonneg {J E : Type} [Fintype J] (d : J → E → ℝ) (t : ℝ) (z : E) :
    0 ≤ oscRadial d t z := sum_nonneg fun _ _ => oscSquare_nonneg _ _

theorem oscRadial_le {J E : Type} [Fintype J] (d : J → E → ℝ) (t : ℝ) (z : E) :
    oscRadial d t z ≤ (Fintype.card J:ℝ)*(4/t^2) := by
  unfold oscRadial
  calc
    _ ≤ ∑ _ : J, 4/t^2 := sum_le_sum fun j _ => oscSquare_le _ _
    _ = _ := by simp [nsmul_eq_mul]

theorem oscRadial_error {J E : Type} [Fintype J] (d : J → E → ℝ) (t R : ℝ)
    (ht : 0 < t) (hR : 0 ≤ R) (htR : t*R ≤ 1) (z : E)
    (hd : ∀ j, |d j z| ≤ R) :
    |oscRadial d t z - (∑ j, (d j z)^2)| ≤ (Fintype.card J:ℝ)*(t^2*R^4) := by
  unfold oscRadial
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |oscSquare t (d j z)-(d j z)^2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, t^2*R^4 := sum_le_sum fun j _ => oscSquare_error t (d j z) R ht hR (hd j) htR
    _ = _ := by simp [nsmul_eq_mul]

theorem oscRadial_mem {J E F : Type} [Fintype J] [AddCommGroup F]
    (L : F → E → ℝ) (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z)
    (d : J → E → ℝ) (t : ℝ) (q : J → F)
    (hq : ∀ j z, L (q j) z = t*d j z) :
    (fun z => (oscRadial d t z:ℂ)) ∈ (finiteFourierHom L h0 ha).range := by
  let S := (finiteFourierHom L h0 ha).range
  have hmem (j : J) : (fun z => (Real.cos (t*d j z):ℂ)) ∈ S := by
    have h := finiteFourier_cos_mem L h0 ha (q j)
    simp_rw [hq] at h
    exact h
  have hsq (j : J) : (fun z => (oscSquare t (d j z):ℂ)) ∈ S := by
    have he : (fun z => (oscSquare t (d j z):ℂ)) =
        ((2/t^2:ℝ):ℂ) • ((1:E→ℂ) - (fun z => (Real.cos (t*d j z):ℂ))) := by
      funext z
      simp [oscSquare,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub,div_mul_eq_mul_div]
    rw [he]
    exact S.smul_mem (S.sub_mem S.one_mem (hmem j)) _
  have he : (fun z => (oscRadial d t z:ℂ)) = ∑ j, (fun z => (oscSquare t (d j z):ℂ)) := by
    funext z
    simp [oscRadial,Complex.ofReal_sum,Finset.sum_apply]
  rw [he]
  exact S.sum_mem fun j _ => hsq j

#print axioms oscSquare_error
#print axioms oscRadial_error
#print axioms oscRadial_mem
end
end RosWeighted
