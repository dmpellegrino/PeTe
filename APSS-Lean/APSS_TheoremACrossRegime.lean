import APSS_TheoremADualRegime
import APSS_RademacherTypeSmall

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- The square-function majorant for the bounded part of the manuscript split. -/
theorem cross_light_dual_bound {m n : ℕ} {a b s t K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hα : a*s+s/2=1) (hβ : 2*b+2/t=1) (hK : 0 ≤ K)
    (ν : Fin n → ℝ) (hν : ∀ j, 0 ≤ ν j) (hνn : ∑ j, ν j = 1)
    (L H : Fin m → ℝ) (hL : ∀ i, 0 ≤ L i) (hH : ∀ i, 0 ≤ H i)
    (w : Fin m → Fin n → ℝ) (hw : ∀ i, ∑ j, (w i j)^2 ≤ H i) :
    matrixDualSup s t (fun i j => K*L i*(ν j)^a*w i j) ≤
      K*(∑ i, (L i)^(1/b)*(H i)^(1/(2*b)))^b := by
  let P := ∑ i, (L i)^(1/b)*(H i)^(1/(2*b))
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hL i) _) (Real.rpow_nonneg (hH i) _)
  have h₁ : (1/(a*s)).HolderConjugate (1/(s/2)) :=
    Real.holderConjugate_one_div (by positivity) (by positivity) hα
  have h₂ : (1/(2*b)).HolderConjugate (1/(2/t)) :=
    Real.holderConjugate_one_div (by positivity) (by positivity) hβ
  apply dualSup_upper_of_test_power _ hs ht (mul_nonneg hK (Real.rpow_nonneg hP _))
  intro y
  let Q : Fin n → ℝ := fun j => ∑ i, (L i)^2*(w i j)^2*(y.val i)^2
  have hQ (j : Fin n) : 0 ≤ Q j := by dsimp [Q]; positivity
  have hy2 : (∑ i, |y.val i|^t)^(2/t) ≤ 1 := by
    simpa using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, |y.val i|^t) y.property (by positivity : 0 ≤ 2/t)
  have hfirst : ∑ j, (ν j)^(a*s)*(Q j)^(s/2) ≤ (∑ j,Q j)^(s/2) := by
    have HH := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun j => (ν j)^(a*s)) (g := fun j => (Q j)^(s/2)) Finset.univ h₁
      (fun j _ => Real.rpow_nonneg (hν j) _) (fun j _ => Real.rpow_nonneg (hQ j) _)
    simp_rw [← Real.rpow_mul (hν _), ← Real.rpow_mul (hQ _),
      show (a*s)*(1/(a*s))=1 by field_simp,show (s/2)*(1/(s/2))=1 by field_simp,
      Real.rpow_one,one_div_div,div_one,hνn,Real.one_rpow,one_mul] at HH
    exact HH
  have hswap : ∑ j, Q j ≤ ∑ i, (L i)^2*H i*(y.val i)^2 := by
    dsimp [Q]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = (L i)^2*(∑ j,(w i j)^2)*(y.val i)^2 := by rw [Finset.mul_sum,Finset.sum_mul]
      _ ≤ _ := by gcongr; exact hw i
  have hsecond : (∑ i, (L i)^2*H i*(y.val i)^2) ≤ P^(2*b) := by
    have HH := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun i => (L i)^2*H i) (g := fun i => |y.val i|^2) Finset.univ h₂
      (fun i _ => mul_nonneg (sq_nonneg _) (hH i)) (fun i _ => by positivity)
    simp_rw [Real.mul_rpow (sq_nonneg _) (hH _),← Real.rpow_two (L _),
      ← Real.rpow_mul (hL _),← Real.rpow_two (|y.val _|),← Real.rpow_mul (abs_nonneg _),
      show (2:ℝ)*(1/(2*b))=1/b by field_simp,
      show (2:ℝ)*(1/(2/t))=t by field_simp,
      show 1/(1/(2*b))=2*b by simp,show 1/(1/(2/t))=2/t by simp,
      Real.rpow_two,sq_abs] at HH
    exact HH.trans (mul_le_of_le_one_right (Real.rpow_nonneg hP _) hy2)
  rw [dualTest_power_eq _ _ hs,Real.mul_rpow hK (Real.rpow_nonneg hP _),← Real.rpow_mul hP]
  have hterm (j : Fin n) :
      (∑ i, (y.val i*(K*L i*(ν j)^a*w i j))^2)^(s/2) =
        K^s*((ν j)^(a*s)*(Q j)^(s/2)) := by
    have he : ∑ i, (y.val i*(K*L i*(ν j)^a*w i j))^2 = K^2*((ν j)^a)^2*Q j := by
      dsimp [Q]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he,Real.mul_rpow (by positivity) (hQ j),Real.mul_rpow (sq_nonneg _) (sq_nonneg _),
      ← Real.rpow_two K,← Real.rpow_two ((ν j)^a),← Real.rpow_mul hK,
      ← Real.rpow_mul (Real.rpow_nonneg (hν j) _),← Real.rpow_mul (hν j)]
    ring_nf
  simp_rw [hterm,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK _)
  refine hfirst.trans ?_
  have hthird := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hQ j) (hswap.trans hsecond) (by positivity : 0 ≤ s/2)
  rw [← Real.rpow_mul hP,show 2*b*(s/2)=b*s by ring] at hthird
  exact hthird

/-- The heavy part is controlled by the row ℓ_s norm of its ℓ_{p*} lengths. -/
theorem cross_heavy_dual_bound {m n : ℕ} {s t u : ℝ}
    (hs : 0 < s) (hs2 : s ≤ 2) (ht : 0 < t) (hu : 0 < u)
    (hh : (u/s).HolderConjugate (t/s)) (W : Fin m → Fin n → ℝ) :
    matrixDualSup s t W ≤
      (∑ i, (∑ j, |W i j|^s)^(u/s))^(1/u) := by
  let U : Fin m → ℝ := fun i => ∑ j, |W i j|^s
  have hU (i : Fin m) : 0 ≤ U i := by dsimp [U]; positivity
  apply dualSup_upper_of_test_power _ hs ht (by positivity)
  intro y
  rw [dualTest_power_eq _ _ hs,← Real.rpow_mul (by positivity),show 1/u*s=s/u by ring]
  have H (j : Fin n) : (∑ i, (y.val i*W i j)^2)^(s/2) ≤ ∑ i, |y.val i|^s*|W i j|^s := by
    have HH := sum_rpow_subadditive Finset.univ (fun i => (y.val i*W i j)^2)
      (fun i => sq_nonneg _) (by positivity : 0 < s/2) (by linarith : s/2 ≤ 1)
    simp_rw [← sq_abs (y.val _*W _ _),← Real.rpow_two (|y.val _*W _ _|),
      ← Real.rpow_mul (abs_nonneg _),show (2:ℝ)*(s/2)=s by ring,abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at HH
    simpa only [Real.rpow_two,sq_abs,mul_pow] using HH
  calc
    _ ≤ ∑ j, ∑ i, |y.val i|^s*|W i j|^s := Finset.sum_le_sum fun j _ => H j
    _ = ∑ i, U i*|y.val i|^s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [U]
      rw [← Finset.mul_sum,mul_comm]
    _ ≤ _ := by
      have HH := Real.inner_le_Lp_mul_Lq_of_nonneg (f := U) (g := fun i => |y.val i|^s) Finset.univ hh (fun i _ => hU i) (fun i _ => by positivity)
      simp_rw [← Real.rpow_mul (abs_nonneg _),show s*(t/s)=t by field_simp,
        show 1/(u/s)=s/u by field_simp,show 1/(t/s)=s/t by field_simp] at HH
      refine HH.trans (mul_le_of_le_one_right (by positivity) ?_)
      simpa only [Real.one_rpow] using Real.rpow_le_rpow
        (by positivity : 0 ≤ ∑ i, |y.val i|^t) y.property (by positivity : 0 ≤ s/t)

#print axioms cross_light_dual_bound
#print axioms cross_heavy_dual_bound
end
end APSS
