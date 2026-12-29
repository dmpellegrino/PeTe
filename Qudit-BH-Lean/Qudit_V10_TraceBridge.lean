/- Lemma 6.2: algebraic passage from operators to fourth-order trace coefficients.
   The word representation and random-sign estimate are separate. -/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace QuditTraceBridge
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
variable (τ : A →ₗ[ℝ] ℝ)
def commutator (F G : A) : A := F * G - G * F
theorem trace_commutator (hcyc : ∀ x y : A, τ (x*y) = τ (y*x))
    (F G : A) (hF : star F = F) (hG : star G = G) :
    τ (star (commutator F G) * commutator F G) =
    2 * (τ (F*F*G*G) - τ (F*G*F*G)) := by
  simp only [commutator, star_sub, star_mul, hF, hG, sub_mul, mul_sub, map_sub]
  have h1 : τ (G*F*(F*G)) = τ (F*F*G*G) := by
    simpa only [mul_assoc] using hcyc G (F*F*G)
  have h2 : τ (F*G*(G*F)) = τ (F*F*G*G) := by
    simpa only [mul_assoc] using hcyc (F*G*G) F
  have h3 : τ (G*F*(G*F)) = τ (F*G*F*G) := by
    simpa only [mul_assoc] using hcyc G (F*G*F)
  rw [h1,h2,h3, ← mul_assoc (F*G) F G]
  ring
variable {ι : Type*} [Fintype ι]
def series (S : ι → A) (f : ι → ℝ) : A := ∑ i, f i • S i
theorem series_star (S : ι → A) (f : ι → ℝ)
    (hS : ∀ i, star (S i) = S i) : star (series S f) = series S f := by
  simp [series, star_sum, star_smul, hS, star_trivial]
theorem trace_two (S : ι → A) (f g : ι → ℝ) :
    τ (series S f * series S g) =
      ∑ i, ∑ j, f i * g j * τ (S i * S j) := by
  simp only [series, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_eq_mul]
  ring
theorem trace_four (S : ι → A) (f g h k : ι → ℝ) :
    τ (series S f * series S g * series S h * series S k) =
      ∑ i, ∑ j, ∑ l, ∑ m, f i * g j * h l * k m *
        τ (S i * S j * S l * S m) := by
  simp only [series, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum Finset.univ _ (f i • S i)]
  simp only [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum Finset.univ _ (f i • S i * (g j • S j))]
  simp only [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_eq_mul]
  ring
theorem trace_orthonormal (S : ι → A) (f : ι → ℝ)
    [DecidableEq ι] (hS : ∀ i, star (S i) = S i)
    (horth : ∀ i j, τ (S i * S j) = if i = j then 1 else 0) :
    τ (star (series S f) * series S f) = ∑ i, (f i)^2 := by
  rw [series_star S f hS, trace_two τ S f f]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, pow_two]
theorem trace_commutator_expansion (hcyc : ∀ x y : A, τ (x*y) = τ (y*x))
    (S : ι → A) (f g : ι → ℝ) (hS : ∀ i, star (S i) = S i) :
    τ (star (commutator (series S f) (series S g)) *
      commutator (series S f) (series S g)) =
      2 * (∑ i, ∑ j, ∑ l, ∑ m, f i*f j*g l*g m *
        (τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m))) := by
  rw [trace_commutator τ hcyc _ _ (series_star S f hS) (series_star S g hS)]
  simp only [trace_four τ S, Finset.sum_sub_distrib, mul_sub]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro m hm
  ring
end QuditTraceBridge
#print axioms QuditTraceBridge.trace_commutator
#print axioms QuditTraceBridge.series_star
#print axioms QuditTraceBridge.trace_two
#print axioms QuditTraceBridge.trace_four
#print axioms QuditTraceBridge.trace_orthonormal
#print axioms QuditTraceBridge.trace_commutator_expansion
namespace QuditTraceBridge
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
variable (τ : A →ₗ[ℝ] ℝ)
variable {ι : Type*} [Fintype ι]
def moment (K : ι → ι → ι → ι → ℝ) (f g h k : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ l, ∑ m, f i * g j * h l * k m * K i j l m

theorem fourth_trace_majorant (S : ι → A) (f : ι → ℝ)
    (K : ι → ι → ι → ι → ℝ)
    (hK : ∀ i j l m, |τ (S i*S j*S l*S m)| ≤ K i j l m) :
    τ (series S f * series S f * series S f * series S f) ≤
      moment K (fun i => |f i|) (fun i => |f i|) (fun i => |f i|) (fun i => |f i|) := by
  rw [trace_four τ S]
  unfold moment
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro l hl
  apply Finset.sum_le_sum
  intro m hm
  calc
    f i*f j*f l*f m*τ (S i*S j*S l*S m) ≤
      |f i*f j*f l*f m*τ (S i*S j*S l*S m)| := le_abs_self _
    _ = |f i| * |f j| * |f l| * |f m| * |τ (S i*S j*S l*S m)| := by simp only [abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK i j l m) (by positivity)

theorem commutator_trace_majorant (hcyc : ∀ x y : A, τ (x*y) = τ (y*x))
    (S : ι → A) (f g : ι → ℝ) (hS : ∀ i, star (S i) = S i)
    (K : ι → ι → ι → ι → ℝ)
    (hK : ∀ i j l m, |τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m)| ≤ K i j l m) :
    τ (star (commutator (series S f) (series S g)) *
      commutator (series S f) (series S g)) ≤
      2 * moment K (fun i => |f i|) (fun i => |f i|) (fun i => |g i|) (fun i => |g i|) := by
  rw [trace_commutator_expansion τ hcyc S f g hS]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold moment
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro l hl
  apply Finset.sum_le_sum
  intro m hm
  calc
    f i*f j*g l*g m*(τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m)) ≤
      |f i*f j*g l*g m*(τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m))| := le_abs_self _
    _ = |f i| * |f j| * |g l| * |g m| * |τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m)| := by simp only [abs_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK i j l m) (by positivity)
end QuditTraceBridge
#print axioms QuditTraceBridge.fourth_trace_majorant
#print axioms QuditTraceBridge.commutator_trace_majorant
namespace QuditTraceBridge
open Classical
variable {ι ν : Type*} [Fintype ι] [Fintype ν]
abbrev Quad (ι : Type*) := ι × ι × ι × ι
noncomputable def masked (f : ι → ℝ) (support : ν → ι → Prop) (v : ν) (i : ι) : ℝ :=
  if support v i then f i else 0
noncomputable def onAll (support : ν → ι → Prop) (v : ν) (q : Quad ι) : ℝ :=
  if support v q.1 ∧ support v q.2.1 ∧ support v q.2.2.1 ∧ support v q.2.2.2 then 1 else 0
def quadWeight (f g : ι → ℝ) (q : Quad ι) : ℝ :=
  f q.1 * f q.2.1 * g q.2.2.1 * g q.2.2.2

theorem restricted_weight (f g : ι → ℝ) (support : ν → ι → Prop)
    (v : ν) (q : Quad ι) :
    quadWeight f g q * onAll support v q =
    quadWeight (masked f support v) (masked g support v) q := by
  classical
  unfold quadWeight onAll masked
  by_cases h₁ : support v q.1 <;> by_cases h₂ : support v q.2.1 <;>
    by_cases h₃ : support v q.2.2.1 <;> by_cases h₄ : support v q.2.2.2 <;>
    simp [h₁,h₂,h₃,h₄]

theorem common_site_sum_exchange (K : Quad ι → ℝ) (support : ν → ι → Prop)
    (f g : ι → ℝ) :
    (∑ q : Quad ι, quadWeight f g q * K q * (∑ v : ν, onAll support v q)) =
      ∑ v : ν, ∑ q : Quad ι,
        quadWeight (masked f support v) (masked g support v) q * K q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro q hq
  rw [mul_right_comm, restricted_weight]
end QuditTraceBridge
#print axioms QuditTraceBridge.restricted_weight
#print axioms QuditTraceBridge.common_site_sum_exchange
