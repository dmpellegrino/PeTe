import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer of embedding estimates under the norm equivalence in
Rosenthal's inequality. The classical inequality is an explicit input. -/

namespace RosIndependentTransferCore

noncomputable section

def ScaledFits {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (u : V → ℝ) (target : ∀ N : ℕ, (Fin N → K) → ℝ)
    (D : ℝ) (N : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : V →ₗ[K] (Fin N → K),
    ∀ x, a * u x ≤ target N (T x) ∧ target N (T x) ≤ a * D * u x

variable {K : Type*} [Field K] {V E : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]

theorem to_model (u : V → ℝ) (v : E → ℝ) (target : ∀ N : ℕ, (Fin N → K) → ℝ)
    (U : V ≃ₗ[K] E) (L D : ℝ) {N : ℕ}
    (hD : 0 ≤ D) (hU : ∀ x, u x ≤ v (U x) ∧ v (U x) ≤ L * u x)
    (hf : ScaledFits v target D N) : ScaledFits u target (L*D) N := by
  obtain ⟨a,ha,T,hT⟩ := hf
  refine ⟨a,ha,T.comp U.toLinearMap,?_⟩
  intro x
  change a*u x ≤ target N (T (U x)) ∧ target N (T (U x)) ≤ a*(L*D)*u x
  exact ⟨(mul_le_mul_of_nonneg_left (hU x).1 ha.le).trans (hT (U x)).1,
    ((hT (U x)).2.trans (mul_le_mul_of_nonneg_left (hU x).2
      (mul_nonneg ha.le hD))).trans_eq (by ring)⟩

theorem from_model (u : V → ℝ) (v : E → ℝ) (target : ∀ N : ℕ, (Fin N → K) → ℝ)
    (U : V ≃ₗ[K] E) (L D : ℝ) {N : ℕ}
    (hL : 0 < L) (hD : 0 ≤ D) (hU : ∀ x, u x ≤ v (U x) ∧ v (U x) ≤ L * u x)
    (hf : ScaledFits u target D N) : ScaledFits v target (L*D) N := by
  obtain ⟨a,ha,T,hT⟩ := hf
  refine ⟨a/L,div_pos ha hL,T.comp U.symm.toLinearMap,?_⟩
  intro x
  have hUx := hU (U.symm x)
  rw [U.apply_symm_apply] at hUx
  have hlow : v x / L ≤ u (U.symm x) := by
    exact (div_le_iff₀ hL).2 (by simpa [mul_comm] using hUx.2)
  change a/L*v x ≤ target N (T (U.symm x)) ∧
    target N (T (U.symm x)) ≤ a/L*(L*D)*v x
  constructor
  · exact (show a/L*v x ≤ a*u (U.symm x) by
      rw [show a/L*v x=a*(v x/L) by ring]
      exact mul_le_mul_of_nonneg_left hlow ha.le).trans (hT (U.symm x)).1
  · refine ((hT (U.symm x)).2.trans (mul_le_mul_of_nonneg_left hUx.1
      (mul_nonneg ha.le hD))).trans_eq ?_
    field_simp [hL.ne'] <;> ring

/-- Transfer both dimension bounds, including the factor C = L^(2p)
incurred by changing the distortion. -/
theorem cost_bounds (u : V → ℝ) (v : E → ℝ) (target : ∀ N : ℕ, (Fin N → K) → ℝ)
    (U : V ≃ₗ[K] E) (L C d₀ c B : ℝ) (hL : 1 ≤ L)
    (hC : 0 < C) (hd₀ : 1 ≤ d₀) (hc : 0 < c) (hB : 0 < B)
    (hU : ∀ x, u x ≤ v (U x) ∧ v (U x) ≤ L*u x)
    (F : ℝ → ℝ)
    (hscale : ∀ d > 0, F d ≤ C*F (L*d))
    (hl : ∀ D ≥ 1, ∀ N : ℕ, ScaledFits u target D N → c*F D ≤ (N:ℝ))
    (hu : ∀ D ≥ d₀, ∃ N : ℕ, ScaledFits u target D N ∧ (N:ℝ) ≤ B*F D) :
    (∀ D ≥ 1, ∀ N : ℕ, ScaledFits v target D N → (c/C)*F D ≤ (N:ℝ)) ∧
    (∀ D ≥ L*d₀, ∃ N : ℕ, ScaledFits v target D N ∧ (N:ℝ) ≤ (B*C)*F D) := by
  have hL₀ : 0 < L := by linarith
  constructor
  · intro D hD N hN
    have hx := to_model u v target U L D (by linarith) hU hN
    have hh := hl (L*D) (one_le_mul_of_one_le_of_one_le hL hD) N hx
    calc
      c/C*F D ≤ (c/C)*(C*F (L*D)) :=
        mul_le_mul_of_nonneg_left (hscale D (by linarith)) (div_nonneg hc.le hC.le)
      _ = c*F (L*D) := by field_simp <;> ring
      _ ≤ (N:ℝ) := hh
  · intro D hD
    let t := D/L
    have ht : d₀ ≤ t := (le_div_iff₀ hL₀).2 (by simpa [mul_comm] using hD)
    have ht₀ : 0 < t := by linarith
    obtain ⟨N,hN,hcost⟩ := hu t ht
    have hEq : L*t = D := by dsimp [t]; field_simp
    have hF := hscale t ht₀
    rw [hEq] at hF
    refine ⟨N,?_,?_⟩
    · exact hEq ▸ from_model u v target U L t hL₀ ht₀.le hU hN
    · exact (hcost.trans (mul_le_mul_of_nonneg_left hF hB.le)).trans_eq (by ring)

theorem least_dimension_bounds (P : ℕ → Prop) (lo hi : ℝ)
    (hl : ∀ N : ℕ, P N → lo ≤ (N:ℝ))
    (hu : ∃ N : ℕ, P N ∧ (N:ℝ) ≤ hi) :
    ∃ N : ℕ, P N ∧ (∀ M : ℕ, P M → N ≤ M) ∧ lo ≤ (N:ℝ) ∧ (N:ℝ) ≤ hi := by
  classical
  obtain ⟨M,hM,hMh⟩ := hu
  have hex : ∃ N, P N := ⟨M,hM⟩
  exact ⟨Nat.find hex,Nat.find_spec hex,fun _ h => Nat.find_min' hex h,
    hl (Nat.find hex) (Nat.find_spec hex),
    (by exact_mod_cast Nat.find_min' hex hM : (Nat.find hex:ℝ) ≤ M).trans hMh⟩

#print axioms to_model
#print axioms from_model
#print axioms cost_bounds
#print axioms least_dimension_bounds

end
end RosIndependentTransferCore
