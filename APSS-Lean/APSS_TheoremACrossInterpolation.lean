import APSS_TheoremACrossWeights

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- Hölder interpolation of the ordinary row lengths using the positive
column weights of the crossing regime. -/
theorem cross_row_interpolation {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q a b u : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hα : 2/p+2*a=1) (hgap : (2/p)*b*u+2*a*u/q=1)
    (ν : Fin n → ℝ) (hν : ∀ j, 0 < ν j) (hνn : ∑ j, ν j=1) :
    (∑ i, (∑ j, (A i j)^2)^(u/2))^(1/u) ≤
      ((∑ i, (∑ j, (A i j)^2*(ν j)^(-2*a))^(1/(2*b)))^b)^(2/p) *
      (matrixDOne p q A)^(2*a) := by
  let L : Fin m → ℝ := fun i => ∑ j, (A i j)^2*(ν j)^(-2*a)
  let F : Fin m → ℝ := fun i => ∑ j, (A i j)^2*(ν j)^(2/p)
  let R : Fin m → ℝ := fun i => ∑ j, (A i j)^2
  have hL (i : Fin m) : 0 ≤ L i := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)
  have hF (i : Fin m) : 0 ≤ F i := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)
  have hR (i : Fin m) : 0 ≤ R i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hθ : 0 < 2/p := by positivity
  have hη : 0 < 2*a := by positivity
  have hh : (1/(2/p)).HolderConjugate (1/(2*a)) :=
    Real.holderConjugate_one_div hθ hη hα
  have hRF (i : Fin m) : R i ≤ (L i)^(2/p)*(F i)^(2*a) := by
    let f := fun j : Fin n => (A i j)^2*(ν j)^(-2*a)
    let g := fun j : Fin n => (A i j)^2*(ν j)^(2/p)
    have hf (j : Fin n) : 0 ≤ f j := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)
    have hg (j : Fin n) : 0 ≤ g j := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)
    have HH := Real.inner_le_Lp_mul_Lq_of_nonneg
      (f := fun j => (f j)^(2/p)) (g := fun j => (g j)^(2*a)) Finset.univ hh
      (fun j _ => Real.rpow_nonneg (hf j) _) (fun j _ => Real.rpow_nonneg (hg j) _)
    simp_rw [← Real.rpow_mul (hf _),← Real.rpow_mul (hg _),
      show (2/p)*(1/(2/p))=1 by field_simp,show 2*a*(1/(2*a))=1 by field_simp,
      Real.rpow_one,one_div_div,div_one] at HH
    have he (j : Fin n) : (f j)^(2/p)*(g j)^(2*a) = (A i j)^2 := by
      dsimp [f,g]
      rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hν j).le _),
        Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg (hν j).le _),
        ← Real.rpow_mul (hν j).le,← Real.rpow_mul (hν j).le]
      rw [show ((A i j)^2)^(2/p)*(ν j)^((-2*a)*(2/p))*(((A i j)^2)^(2*a)*(ν j)^((2/p)*(2*a))) =
        (((A i j)^2)^(2/p)*((A i j)^2)^(2*a))*((ν j)^((-2*a)*(2/p))*(ν j)^((2/p)*(2*a))) by ring]
      rw [← Real.rpow_add_of_nonneg (sq_nonneg _) hθ.le hη.le,hα,Real.rpow_one,
        ← Real.rpow_add (hν j),show (-2*a)*(2/p)+(2/p)*(2*a)=0 by ring,Real.rpow_zero,mul_one]
    simp_rw [he] at HH
    simpa only [L,F,R,f,g,inv_inv] using HH
  let x : Fin n → ℝ := fun j => (ν j)^(1/p)
  have hx : ∑ j, |x j|^p ≤ 1 := by
    simp_rw [x,abs_of_nonneg (Real.rpow_nonneg (hν _).le _),← Real.rpow_mul (hν _).le,
      one_div_mul_cancel hp.ne',Real.rpow_one,hνn]
    exact le_rfl
  let X : MatrixTestBall n p := ⟨x,hx⟩
  have hSF : (∑ i, (F i)^(q/2))^(1/q) ≤ matrixDOne p q A := by
    have H := le_csSup (matrixDualSup_bdd hq hp (fun j i => A i j))
      (Set.mem_range_self (f := fun y : MatrixTestBall n p => matrixDualTest q (fun j i => A i j) y.val) X)
    have he : matrixDualTest q (fun j i => A i j) x = (∑ i,(F i)^(q/2))^(1/q) := by
      unfold matrixDualTest
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow,← Real.rpow_two (x j)]
      dsimp [x,F]
      rw [← Real.rpow_mul (hν j).le,show 1/p*2=2/p by ring]
      ring
    change matrixDualTest q (fun j i => A i j) x ≤ matrixDOne p q A at H
    rwa [he] at H
  have hh₂ : (1/((2/p)*b*u)).HolderConjugate (1/(2*a*u/q)) :=
    Real.holderConjugate_one_div (by positivity) (by positivity) hgap
  have H₂ : ∑ i, (R i)^(u/2) ≤
      (∑ i,(L i)^(1/(2*b)))^((2/p)*b*u) * (∑ i,(F i)^(q/2))^(2*a*u/q) := by
    calc
      _ ≤ ∑ i, (L i)^((2/p)*(u/2))*(F i)^((2*a)*(u/2)) := by
        apply Finset.sum_le_sum
        intro i _
        have HH := Real.rpow_le_rpow (hR i) (hRF i) (by positivity : 0 ≤ u/2)
        rwa [Real.mul_rpow (Real.rpow_nonneg (hL i) _) (Real.rpow_nonneg (hF i) _),
          ← Real.rpow_mul (hL i),← Real.rpow_mul (hF i)] at HH
      _ ≤ _ := by
        have HH := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun i => (L i)^((2/p)*(u/2)))
          (g := fun i => (F i)^((2*a)*(u/2))) Finset.univ hh₂
          (fun i _ => Real.rpow_nonneg (hL i) _) (fun i _ => Real.rpow_nonneg (hF i) _)
        simp_rw [← Real.rpow_mul (hL _),← Real.rpow_mul (hF _),
          show (2/p)*(u/2)*(1/((2/p)*b*u))=1/(2*b) by field_simp,
          show (2*a)*(u/2)*(1/(2*a*u/q))=q/2 by field_simp,
          one_div_div,div_one] at HH
        exact HH
  have H' := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hR i) _) H₂ (by positivity : 0 ≤ 1/u)
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hL i) _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hF i) _) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hL i) _),
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hF i) _),
      show (2/p)*b*u*(1/u)=b*(2/p) by field_simp,
      show 2*a*u/q*(1/u)=(1/q)*(2*a) by field_simp,
      Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hL i) _),
      Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hF i) _)] at H'
  exact H'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hF i) _) _) hSF hη.le)
    (Real.rpow_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hL i) _) _) _))

#print axioms cross_row_interpolation
end
end APSS
