import LPChunks.IterationReal
import LPChunks.ComplexTransfer
import LPChunks.Proposition21Closure

namespace PTIterationScale
open Finset PTLewis PTCost
open scoped Classical
noncomputable section
universe u v z
set_option maxHeartbeats 1500000

/-- Theorem A. A single constant works over both fields. -/
theorem theorem_A (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (J : Type u) [Fintype J]
        (a : I → V →ₗ[ℝ] ℝ) (c : J → I → ℝ)
        (n : ℕ) (eta : ℝ), 0 < n → Module.finrank ℝ V = n →
        0 < eta → eta < 1 →
        ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ((uniformSupport w).card : ℝ) ≤
          C*eta^(-2-sigma)*(n : ℝ)^(p/2) + 128*((Fintype.card J : ℝ)+1) ∧
          (∀ j, (∑ i, w i*c j i) = ∑ i, c j i) ∧
          ∀ x, (1-eta)*(∑ i, ‖a i x‖^p) ≤ (∑ i, w i*‖a i x‖^p) ∧
            (∑ i, w i*‖a i x‖^p) ≤ (1+eta)*(∑ i, ‖a i x‖^p)) ∧
      (∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℂ V]
        [FiniteDimensional ℂ V] (J : Type u) [Fintype J]
        (a : I → V →ₗ[ℂ] ℂ) (c : J → I → ℝ)
        (n : ℕ) (eta : ℝ), 0 < n → Module.finrank ℂ V = n →
        0 < eta → eta < 1 →
        ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ((uniformSupport w).card : ℝ) ≤
          C*eta^(-2-sigma)*(n : ℝ)^(p/2) + 128*((Fintype.card J : ℝ)+1) ∧
          (∀ j, (∑ i, w i*c j i) = ∑ i, c j i) ∧
          ∀ x, (1-eta)*(∑ i, ‖a i x‖^p) ≤ (∑ i, w i*‖a i x‖^p) ∧
            (∑ i, w i*‖a i x‖^p) ≤ (1+eta)*(∑ i, ‖a i x‖^p)) := by
  obtain ⟨B,hB,H⟩ := finite_real_support_bound.{u,v,z} p sigma hp hs
    (proposition_2_1 p sigma hp hs)
  have hb : 0 < B := by linarith
  have hp0 : 0 ≤ p := by linarith
  let C := (8*B+1)*(2 : ℝ)^(p/2)
  have hc : 0 < C := by unfold C; positivity
  have bound (s n : ℕ) (eta : ℝ) (he : 0 < eta) :
      max (128*(s : ℝ)) ((8*B+1)*(((↑(2*n) : ℝ))^(p/2)/eta^(2+sigma))) ≤
      C*eta^(-2-sigma)*(n : ℝ)^(p/2) + 128*((s : ℝ)+1) := by
    have h0 : 0 ≤ C*eta^(-2-sigma)*(n : ℝ)^(p/2) := by positivity
    apply max_le
    · linarith
    · rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
        (Nat.cast_nonneg _),show (-2-sigma) = -(2+sigma) by ring,Real.rpow_neg he.le]
      apply le_add_of_le_of_nonneg _ (by positivity)
      unfold C
      exact le_of_eq (by ring)
  refine ⟨C,hc,?_,?_⟩
  · intro I _ V _ _ _ J _ a c n eta hn hd he he1
    obtain ⟨w,hw,ht,hx,hcost⟩ := H I V J a c (2*n) eta (by omega) (by omega) he he1.le
    exact ⟨w,hw,ht.trans (bound _ _ _ he),hcost,by simpa only [Real.norm_eq_abs] using hx⟩
  · intro I _ V _ _ _ J _ a c n eta hn hd he he1
    have hdim : Module.finrank ℝ V ≤ 2*n := by rw [finrank_real_of_complex,hd]
    obtain ⟨w,hw,ht,hx,hcost⟩ := H I V J (realRows a) c (2*n) eta (by omega) hdim he he1.le
    exact ⟨w,hw,ht.trans (bound _ _ _ he),hcost,realRows_relative hp0 a w eta hx⟩

#print axioms theorem_A
end
end PTIterationScale
