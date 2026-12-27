import RosRandom
import RosMGF
import RosEuclid
import RosJensen
import RosBudget
open Finset Real RosKh RosBudget
namespace RosMatrix
variable {N b : ℕ}
def matrix (σ : Fin N → Fin b → Bool) : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun x j := S x (σ j)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,S,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold term
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,S,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold term
    simp only [Pi.smul_apply,smul_eq_mul]
    split <;> ring

lemma unit (x : Fin b → ℝ) (hx : RosEuclid.eucl x = 1) : (∑ i, x i^2) = 1 := by
  unfold RosEuclid.eucl at hx
  rw [← Real.sqrt_eq_rpow] at hx
  simpa [hx] using (Real.sq_sqrt (show 0 ≤ ∑ i, x i^2 from sum_nonneg fun i _ => sq_nonneg _)).symm

lemma center {p C t r : ℝ} (x : Fin b → ℝ) (hr : r ≤ t)
    (h : (∑ ε, exp (t*|S x ε|^p)) ≤ Fintype.card (Fin b → Bool) * exp (C*t)) :
    (∑ ε, exp (t*|S x ε|^p - (C+1)*t)) ≤ Fintype.card (Fin b → Bool)*exp (-r) := by
  simp_rw [Real.exp_sub]
  rw [← Finset.sum_div]
  apply (div_le_div_of_nonneg_right h (exp_pos _).le).trans
  rw [mul_div_assoc,← Real.exp_sub]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)

theorem net_map {p C : ℝ} (hp : 2 < p) (hb : 0 < b) (hn : 0 < N)
    (s : Finset (Fin b → ℝ)) (hu : ∀ x ∈ s, RosEuclid.eucl x = 1)
    (hbudget : (s.card:ℝ)*2 * exp (-(N*rate p b)) < 1)
    (hm : ∀ x : Fin b → ℝ, (∑ i,x i^2) = 1 →
      let t := (1/16:ℝ)*(b:ℝ)^(1-p/2)
      (∑ ε, exp (t*|S x ε|^p)) ≤ Fintype.card (Fin b → Bool)*exp (C*t)) :
    ∃ T : (Fin b → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x ∈ s,
      1 ≤ ((2:ℝ)^(p/2)/N) * (∑ i,|T x i|^p) ∧
      ((2:ℝ)^(p/2)/N) * (∑ i,|T x i|^p) ≤ 2^(p/2)*(C+1) := by
  let t := (1/16:ℝ)*(b:ℝ)^(1-p/2)
  have ht : 0 < t := by unfold t; positivity
  have hrt : rate p b ≤ t := by
    unfold t rate
    apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  let f := fun (x : Fin b → ℝ) (i : Bool) (ε : Fin b → Bool) =>
    if i then t*|S x ε|^p - (C+1)*t else (1/48:ℝ)*(1/2 - S x ε^2)
  have hf : ∀ x ∈ s, ∀ i, ∑ ε, exp (f x i ε) ≤ Fintype.card (Fin b → Bool)*exp (-rate p b) := by
    intro x hx i
    have he := unit x (hu x hx)
    cases i
    · apply (RosLow.low x he).trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [(rate_bounds hp hb).2])) (by positivity)
    · exact center x hrt (hm x he)
  obtain ⟨σ,H⟩ := RosRandom.simultaneous N s f _ hf hbudget
  refine ⟨matrix σ, ?_⟩
  intro x hx
  have hl := H x hx false
  have hh := H x hx true
  simp only [f, Bool.false_eq_true, ↓reduceIte, ← mul_sum, sum_sub_distrib, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at hl hh
  constructor
  · apply RosJensen.lower hp hn (matrix σ x)
    change (N:ℝ)/2 ≤ ∑ j, S x (σ j)^2
    linarith
  · have h : ∑ i, |matrix σ x i|^p ≤ (N:ℝ)*(C+1) := by
      apply le_of_mul_le_mul_left _ ht
      change t*(∑ j, |S x (σ j)|^p) ≤ _
      linarith
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^(p/2)/N)).trans_eq
      (by field_simp; ring)
#print axioms net_map
end RosMatrix
