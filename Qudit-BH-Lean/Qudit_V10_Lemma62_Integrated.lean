/- Integration of the trace algebra with the exact 3^r moment estimate.
   Explicit model-specific premises: orthogonality and pointwise trace bounds.
   The concrete tracial representation remains a separate obligation. -/
import Qudit_V10_TraceBridge
import Qudit_V10_Lemma62

open scoped BigOperators
namespace QuditIntegrated62
open QuditTraceBridge QuditFourth
noncomputable section
open Classical
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
variable {α ν : Type*} [Fintype α] [Fintype ν]
variable (τ : A →ₗ[ℝ] ℝ)
variable (r : ℕ)
local notation "W" => Words α r

theorem moment_eq_quad (K : W × W × W × W → ℝ) (f g h k : W → ℝ) :
    moment (fun i j l m => K (i,j,l,m)) f g h k =
      ∑ q : QuditFourth.Quad W, K q * wt f g h k q := by
  unfold moment
  simp only [Fintype.sum_prod_type, wt]
  congr 1
  ext i
  congr 1
  ext j
  congr 1
  ext l
  congr 1
  ext m
  ring

theorem fourth_estimate (S : W → A) (f : W → ℝ)
    (hs : ∀ i, star (S i) = S i)
    (horth : ∀ i j, τ (S i*S j) = if i = j then 1 else 0)
    (hK : ∀ i j l m, |τ (S i*S j*S l*S m)| ≤ tensorKernel r (i,j,l,m)) :
    τ (series S f * series S f * series S f * series S f) ≤
      (3 : ℝ)^r * (τ (star (series S f) * series S f))^2 := by
  rw [trace_orthonormal τ S f hs horth]
  calc
    _ ≤ moment (fun i j l m => tensorKernel r (i,j,l,m))
      (fun i => |f i|) (fun i => |f i|) (fun i => |f i|) (fun i => |f i|) :=
        fourth_trace_majorant τ S f _ hK
    _ ≤ _ := by
      rw [moment_eq_quad]
      simpa only [sq_abs] using fourth_moment r (fun i => |f i|) (fun i => abs_nonneg _)

theorem masked_abs_sq (support : ν → W → Prop) (v : ν) (f : W → ℝ) (i : W) :
    masked (fun i => |f i|) support v i ^ 2 = masked f support v i ^ 2 := by
  unfold masked
  by_cases h : support v i <;> simp [h, sq_abs]

theorem commutator_estimate (S : W → A) (f g : W → ℝ)
    (support : ν → W → Prop)
    (hs : ∀ i, star (S i) = S i)
    (horth : ∀ i j, τ (S i*S j) = if i = j then 1 else 0)
    (hcyc : ∀ x y : A, τ (x*y) = τ (y*x))
    (hK : ∀ i j l m, |τ (S i*S j*S l*S m) - τ (S i*S l*S j*S m)| ≤
      tensorKernel r (i,j,l,m) * (∑ v : ν, onAll support v (i,j,l,m))) :
    τ (star (commutator (series S f) (series S g)) *
      commutator (series S f) (series S g)) ≤
      2 * (3 : ℝ)^r * ∑ v : ν,
        τ (star (series S (masked f support v)) * series S (masked f support v)) *
        τ (star (series S (masked g support v)) * series S (masked g support v)) := by
  simp_rw [trace_orthonormal τ S _ hs horth]
  calc
    _ ≤ 2 * moment (fun i j l m => tensorKernel r (i,j,l,m) *
      (∑ v : ν, onAll support v (i,j,l,m))) (fun i => |f i|) (fun i => |f i|)
      (fun i => |g i|) (fun i => |g i|) := commutator_trace_majorant τ hcyc S f g hs _ hK
    _ = 2 * ∑ v : ν, ∑ q : QuditFourth.Quad W,
        quadWeight (masked (fun i => |f i|) support v)
          (masked (fun i => |g i|) support v) q * tensorKernel r q := by
      congr 1
      rw [moment_eq_quad r (fun q : QuditFourth.Quad W => tensorKernel r q * (∑ v : ν, onAll support v q)) _ _ _ _]
      rw [← common_site_sum_exchange (tensorKernel r) support]
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight wt
      ring
    _ ≤ 2 * ∑ v : ν, (3 : ℝ)^r *
      (∑ i, masked f support v i ^ 2) * (∑ i, masked g support v i ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro v hv
      have hf : ∀ i, 0 ≤ masked (fun i => |f i|) support v i := by
        intro i
        unfold masked
        split <;> positivity
      have hg : ∀ i, 0 ≤ masked (fun i => |g i|) support v i := by
        intro i
        unfold masked
        split <;> positivity
      have hm := mixed_pair_moment r _ _ hf hg
      simp_rw [masked_abs_sq] at hm
      convert hm using 1
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight wt
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring
end
end QuditIntegrated62
#print axioms QuditIntegrated62.fourth_estimate
#print axioms QuditIntegrated62.commutator_estimate
