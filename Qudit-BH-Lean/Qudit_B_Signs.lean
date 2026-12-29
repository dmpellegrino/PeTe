import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic
open scoped BigOperators
open Real Classical
namespace QuditSigns
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]
def sign (b : Bool) : ℝ := if b then 1 else -1
def eval (a : I → ℝ) (s : I → Bool) := ∑ i, sign (s i) * a i

theorem mgf (a : I → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (t : ℝ) :
    ∑ s : I → Bool, exp (t * eval a s) ≤
      (Fintype.card (I → Bool) : ℝ) * exp (t^2/2) := by
  classical
  have local_est (i : I) :
      ∑ b : Bool, exp (t * (sign b * a i)) ≤ 2 * exp (t^2/2 * a i^2) := by
    rw [Fintype.sum_bool]
    simp only [sign,if_true,Bool.false_eq_true,if_false,one_mul,neg_mul,mul_neg]
    have h := cosh_le_exp_half_sq (t * a i)
    rw [cosh_eq,show (t * a i)^2/2 = t^2/2 * a i^2 by ring] at h
    linarith
  simp only [eval,Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b => exp (t * (sign b * a i)))]
  apply le_trans (Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => local_est i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Real.exp_sum,
      ← Finset.mul_sum,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) ha)) (by positivity)

def cost (t x : ℝ) := exp (t*x) + exp ((-t)*x)

theorem simultaneous (a : J → I → ℝ) (ha : ∀ j, ∑ i, a j i ^ 2 ≤ 1)
    {t : ℝ} (ht : 0 < t) (hc : 2 * (Fintype.card J : ℝ) < exp (t^2/2)) :
    ∃ s : I → Bool, ∀ j, |eval (a j) s| < t := by
  classical
  have hsum (j : J) : ∑ s, cost t (eval (a j) s) ≤
      2 * ((Fintype.card (I → Bool) : ℝ) * exp (t^2/2)) := by
    simp only [cost,Finset.sum_add_distrib,two_mul]
    apply add_le_add (mgf _ (ha j) t)
    simpa only [neg_sq] using mgf _ (ha j) (-t)
  by_contra! h
  have hs (s : I → Bool) : exp (t^2) ≤ ∑ j, cost t (eval (a j) s) := by
    obtain ⟨j,hj⟩ := h s
    apply le_trans _ (Finset.single_le_sum (f := fun k => cost t (eval (a k) s))
      (fun _ _ => by unfold cost; positivity) (Finset.mem_univ j))
    unfold cost
    rcases le_abs.mp hj with h1|h1
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr (by nlinarith))
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hs s)
  rw [Finset.sum_comm] at tot
  have fin := tot.trans (Finset.sum_le_sum (fun j _ => hsum j))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at fin
  have eq : exp (t^2) = exp (t^2/2)*exp (t^2/2) := by rw [← Real.exp_add]; ring_nf
  rw [eq] at fin
  have hpos : 0 < (Fintype.card (I → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  nlinarith only [fin,mul_lt_mul_of_pos_right hc
    (mul_pos hpos (Real.exp_pos (t^2/2)))]

theorem test_size {n : ℕ} (hn : 0 < n) (hc : Fintype.card J ≤ 9^(3*n)) :
    2 * (Fintype.card J : ℝ) < exp ((6 * Real.sqrt n)^2/2) := by
  have h0 : 2 ≤ (2:ℝ)^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  have h1 : (Fintype.card J : ℝ) ≤ (9:ℝ)^(3*n) := by exact_mod_cast hc
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h3 : (2:ℝ)*9^3 < exp 18 := by
    calc
      _ < (2:ℝ)^18 := by norm_num
      _ ≤ (exp 1)^18 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ (2:ℝ)^n * 9^(3*n) := mul_le_mul h0 h1 (by positivity) (by positivity)
    _ = (2*9^3:ℝ)^n := by rw [mul_pow,pow_mul]
    _ < (exp 18)^n := pow_lt_pow_left₀ h3 (by norm_num) hn.ne'
    _ = _ := by rw [← Real.exp_nat_mul,mul_pow,Real.sq_sqrt (by positivity)]; ring_nf

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
theorem triple_energy (x : U → ℝ) (y : V → ℝ) (z : W → ℝ) :
    (∑ p : U × V × W, (x p.1 * y p.2.1 * z p.2.2)^2) =
      (∑ i, x i ^ 2) * (∑ j, y j ^ 2) * (∑ k, z k ^ 2) := by
  rw [mul_assoc, Finset.sum_mul, Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type,mul_pow,mul_assoc,Finset.mul_sum]

theorem trilinear_signs {n : ℕ} (hn : 0 < n) (hc : Fintype.card J ≤ 9^(3*n))
    (x : J → U → ℝ) (y : J → V → ℝ) (z : J → W → ℝ)
    (hx : ∀ j, ∑ i, x j i ^ 2 ≤ 1) (hy : ∀ j, ∑ i, y j i ^ 2 ≤ 1)
    (hz : ∀ j, ∑ i, z j i ^ 2 ≤ 1) :
    ∃ s : U × V × W → Bool, ∀ j,
      |∑ i, ∑ k, ∑ l, sign (s (i,k,l)) * (x j i * y j k * z j l)| < 6 * Real.sqrt n := by
  let a := fun j (p : U × V × W) => x j p.1 * y j p.2.1 * z j p.2.2
  have he (j) : ∑ p, a j p ^ 2 ≤ 1 := by
    unfold a
    rw [triple_energy]
    exact (mul_le_of_le_one_right (by positivity) (hz j)).trans
      ((mul_le_of_le_one_right (by positivity) (hy j)).trans (hx j))
  obtain ⟨s,hs⟩ := simultaneous a he (by positivity) (test_size hn hc)
  exact ⟨s,fun j => by simpa only [eval,a,Fintype.sum_prod_type] using hs j⟩

#print axioms mgf
#print axioms simultaneous
#print axioms test_size
#print axioms trilinear_signs
end
end QuditSigns
