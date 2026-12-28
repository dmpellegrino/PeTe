import RosWeighted

open scoped ENNReal
open Finset

namespace RosWeighted
noncomputable section

variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The second norm in the revised Theorem A. -/
def Y {K : Type} [NormedField K] (w : Fin n → ℝ) (x : Fin n → K) : ℝ :=
  ((RosComplex.lp p x)^p.toReal +
    (∑ i, (w i * ‖x i‖)^2)^(p.toReal/2))^(1/p.toReal)

/-- Cost at a cutoff k, with Lean's zero-based indexing. -/
def costAt (w : Fin n → ℝ) (D : ℝ) (k : Fin (n+1)) : ℝ :=
  (k.val : ℝ)^(p.toReal/2) / D^p.toReal +
    (∑ i : Fin n, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0)^(p.toReal-1) /
      D^(2*p.toReal)

def F (w : Fin n → ℝ) (D : ℝ) : ℝ :=
  (n : ℝ) + sInf (Set.range (costAt p w D))

/-- A direct reuse of the old Khintchine estimate, now with an arbitrary
nonnegative test vector z. -/
theorem weighted_khintchine (hp : 0 < p.toReal) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (a z : Fin n → ℝ), (∀ i, 0 ≤ z i) →
      (∑ ε : Fin n → Bool, |∑ i, (if ε i then a i * Real.sqrt (z i)
        else -(a i * Real.sqrt (z i)))|^p.toReal) ≤
        (Fintype.card (Fin n → Bool):ℝ)*B*(∑ i, a i^2*z i)^(p.toReal/2) := by
  obtain ⟨B, hB, h⟩ := RosKh.real p.toReal hp
  refine ⟨B, hB, ?_⟩
  intro n a z hz
  have hs : (∑ i, (a i * Real.sqrt (z i))^2) = ∑ i, a i^2*z i := by
    apply sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hz i)]
  simpa only [hs] using h n (fun i => a i * Real.sqrt (z i))

#print axioms weighted_khintchine
end
end RosWeighted
