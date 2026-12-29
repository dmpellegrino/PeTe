import Translation

namespace TypicalBH
open Radial Torus MeasureTheory Real
variable {n : ℕ} {Λ Γ : Finset (Fin n → ℕ)} [Nonempty ↥Γ]

/-- Conditional small-ball estimate with two coefficients held fixed. -/
theorem smallFiberBound (a : Coeff Γ → ↥Λ → ℂ) (h : T n → ℂ)
    (ha : ∀ b z, poly Λ (a b) z = h z + poly Γ (coeffs b) z)
    {N m : ℝ} (hn : 3 ≤ N) (hg : (Γ.card:ℝ) = N-2)
    (E : Set (Coeff Γ))
    (he : ∀ b ∈ E, supDisc Λ (a b)^2 ≤ 2*N*N^(1/m)) :
    (gaussian (Coeff Γ)).real E ≤
      exp (-(N-2)*exp (-(2*N^(1+1/m)/(N-2)))) := by
  have hn0 : 0 < N := by linarith
  have hn2 : 0 < N-2 := by linarith
  let s := √(2*N*N^(1/m)/(N-2))
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = 2*N*N^(1/m)/(N-2) := sq_sqrt (by positivity)
  refine le_trans (measureReal_mono ?_) ((lemma39 Γ h one_pos hs).trans
    ((Disk.exp_bound s Γ.card).trans_eq ?_))
  · intro b hb z
    have c : Continuous (discPoly Λ (a b)) := by unfold discPoly; fun_prop
    let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    let v : Fin n → Disc := fun j => ⟨z j, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Circle.norm_coe _).le⟩
    have hle : ‖poly Λ (a b) z‖ ≤ supDisc Λ (a b) :=
      le_ciSup (isCompact_range c.norm).bddAbove v
    rw [Complex.ofReal_one, one_mul, one_mul, ← ha, hg]
    refine hle.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, hs2, sq_sqrt hn2.le, div_mul_cancel₀ _ hn2.ne']
    exact he b hb
  · rw [hg, hs2, rpow_add hn0, rpow_one, ← mul_assoc 2 N]

theorem smallFiber (a : Coeff Γ → ↥Λ → ℂ) (h : T n → ℂ)
    (ha : ∀ b z, poly Λ (a b) z = h z + poly Γ (coeffs b) z)
    {m : ℕ} (hm : 0 < m) (hn : 3 ≤ (Λ.card : ℝ))
    (hg : (Γ.card:ℝ) = (Λ.card:ℝ)-2) :
    let N := (Λ.card:ℝ)
    (gaussian (Coeff Γ)).real {b | 1 < ratio m (a b) ∧ energy (a b) ≤ 2*N} ≤
      exp (-(N-2)*exp (-(2*N^(1+1/(m:ℝ))/(N-2)))) := by
  intro N
  refine smallFiberBound a h ha hn hg _ ?_
  intro b hb
  refine (levelSet hm one_pos (a b) hb.1 hb.2).trans_eq ?_
  ring

#print axioms smallFiberBound
#print axioms smallFiber
end TypicalBH

