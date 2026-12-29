import Ratios
namespace TypicalBH
open Real

theorem realNormD {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 0 < m) (a : ι → ℝ) :
    let q := 2*(m:ℝ)/(m+1)
    (∑ i, |a i|^q)^(1/q) ≤ (Fintype.card ι:ℝ)^(1/(2*(m:ℝ))) * √(∑ i, (a i)^2) := by
  intro q
  rw [show 1/q = ((m:ℝ)+1)/(2*m) by unfold q; rw [one_div, inv_div]]
  simpa only [q, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    coefficientBound hm (fun i => (a i : ℂ))

#print axioms realNormD
end TypicalBH
