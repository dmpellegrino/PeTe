import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators
noncomputable section
namespace QuditHadamard

variable {I : Type} [Fintype I]
def mix (A : I → I → ℝ) (x : I → ℝ) (j : I) : ℝ :=
  ∑ i, A j i * x i

structure Flat (A : I → I → ℝ) : Prop where
  entry : ∀ i j, (A i j)^2 * Fintype.card I = 1
  energy : ∀ x, ∑ i, (mix A x i)^2 = ∑ i, (x i)^2

def twice (A : I → I → ℝ) (i j : Bool × I) : ℝ :=
  (if i.1 && j.1 then -A i.2 j.2 else A i.2 j.2) / Real.sqrt 2

theorem pair_sq (x y : ℝ) :
    ((x+y)/Real.sqrt 2)^2 + ((x-y)/Real.sqrt 2)^2 = x^2 + y^2 := by
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem twice_flat {A : I → I → ℝ} (ha : Flat A) : Flat (twice A) := by
  constructor
  · rintro ⟨b,i⟩ ⟨c,j⟩
    simp only [twice, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    split <;> nlinarith [ha.entry i j]
  intro x
  let u := fun i => x (false,i)
  let v := fun i => x (true,i)
  have h (i : I) : mix (twice A) x (true,i) ^ 2 + mix (twice A) x (false,i) ^ 2 =
      mix A u i ^ 2 + mix A v i ^ 2 := by
    rw [← pair_sq (mix A u i) (mix A v i), add_comm (mix (twice A) x (true,i) ^ 2)]
    simp [mix,Fintype.sum_prod_type,Fintype.sum_bool,twice,div_mul_eq_mul_div,
      ← Finset.sum_div,Finset.sum_neg_distrib,u,v]
    ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,
    ← Finset.sum_add_distrib,Finset.sum_congr rfl (fun i _ => h i),
    Finset.sum_add_distrib,ha.energy,ha.energy,add_comm]
  
theorem flat_pow (m : ℕ) : ∃ A : Fin (2^m) → Fin (2^m) → ℝ, Flat A := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => 1, ?_⟩
    constructor <;> simp [mix]
  | succ m ih =>
    obtain ⟨A,ha⟩ := ih
    let e : Fin (2^(m+1)) ≃ Bool × Fin (2^m) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    have hb := twice_flat ha
    refine ⟨fun i j => twice A (e i) (e j), ?_⟩
    constructor
    · intro i j
      rw [Fintype.card_congr e]
      exact hb.entry _ _
    intro x
    have r (i) : mix (fun i j => twice A (e i) (e j)) x i =
        mix (twice A) (x ∘ e.symm) (e i) :=
      Fintype.sum_equiv e _ _ (fun j => by simp)
    simp_rw [r]
    rw [Equiv.sum_comp e (fun i => mix (twice A) (x ∘ e.symm) i ^ 2),hb.energy]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem level_matrix {q : ℕ} (hq : ∃ m : ℕ, q = 2^m) (d : ℕ) :
    ∃ A : Fin (q^d) → Fin (q^d) → ℝ, Flat A := by
  obtain ⟨m,rfl⟩ := hq
  rw [← pow_mul]
  exact flat_pow _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def combine (A : I → I → ℝ) (P : I → E) (i : I) : E :=
  ∑ j, A j i • P j

theorem combine_eq (A : I → I → ℝ) (P : I → E) (t : I → ℝ) :
    (∑ i, t i • combine A P i) = ∑ j, mix A t j • P j := by
  simp only [combine,Finset.smul_sum,smul_smul,mix,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (t _) (A _ _)]

theorem combine_bound {A : I → I → ℝ} (ha : Flat A) (P : I → E) (C : ℝ)
    (hp : ∀ t : I → ℝ, ‖∑ i, t i • P i‖ ≤ C * Real.sqrt (∑ i, t i ^ 2))
    (t : I → ℝ) : ‖∑ i, t i • combine A P i‖ ≤ C * Real.sqrt (∑ i, t i ^ 2) := by
  rw [combine_eq]
  simpa only [ha.energy] using hp (mix A t)

theorem flat_sum_bound [Nonempty I] (P : I → E) (C : ℝ)
    (hp : ∀ t : I → ℝ, ‖∑ i, t i • P i‖ ≤ C * Real.sqrt (∑ i, t i ^ 2)) :
    ‖∑ i, (Real.sqrt (Fintype.card I))⁻¹ • P i‖ ≤ C := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (∑ _i : I, (Real.sqrt (Fintype.card I))⁻¹ ^ 2) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_pow,Real.sq_sqrt hc.le,
      mul_inv_cancel₀ hc.ne']
  simpa only [he,Real.sqrt_one,mul_one] using hp (fun _ => (Real.sqrt (Fintype.card I))⁻¹)

theorem step_modulus {A : I → I → ℝ} (ha : Flat A) {u : ℝ} {M : ℕ}
    (hu : u^2 * M = 1) (i j : I) :
    (A j i * u)^2 * ((Fintype.card I : ℝ) * M) = 1 := by
  rw [mul_pow,mul_mul_mul_comm,ha.entry,hu,one_mul]

#print axioms flat_pow
#print axioms level_matrix
#print axioms combine_bound
#print axioms flat_sum_bound
#print axioms step_modulus
end QuditHadamard
