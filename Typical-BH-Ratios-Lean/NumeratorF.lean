import ReductionF
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section

def normF {m n : ℕ} (a : Coeff (supportF m n)) :=
  (∑ s : Fin m → Fin n, ‖a (equivF m n s)‖ ^ (2*(m:ℝ)/(m+1))) ^ (((m:ℝ)+1)/(2*m))

theorem identityF {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) (a : Coeff (supportF m n)) :
    normF a / √((n^m:ℕ):ℝ) = √(n:ℝ)*numeratorC m a := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : ((n^m:ℕ):ℝ)^(1/(2*(m:ℝ))) = √(n:ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow,
      show (m:ℝ) * (1/(2*(m:ℝ))) = 1/2 by field_simp]
  have hn' : 0 < n := by omega
  unfold normF numeratorC
  rw [← Equiv.sum_comp (equivF m n) (fun i => ‖a i‖ ^ (2*(m:ℝ)/(m+1))),cardF]
  have e : ((n^m:ℕ):ℝ)^(((m:ℝ)+1)/(2*m)) = √((n^m:ℕ):ℝ)*√(n:ℝ) := by
    rw [show ((m:ℝ)+1)/(2*m) = 1/2 + 1/(2*(m:ℝ)) by field_simp,
      Real.rpow_add (by positivity),← sqrt_eq_rpow,h]
  rw [e]
  field_simp

theorem lemma927 {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun m : ℕ => (gaussian (Coeff (supportF m n))).real
      {a | ε < |normF a / √((n^m:ℕ):ℝ) - √(n:ℝ)|}) atTop (𝓝 0) := by
  have hp : 0 < √(n:ℝ) := by positivity
  have hl := numeratorF (d := fun m => m*n) (fun m => supportF m n)
    (cardLimitF hn) _ (div_pos he hp)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro a ha
  change ε < |normF a / √((n^m:ℕ):ℝ) - √(n:ℝ)| at ha
  rw [identityF hm hn,← mul_sub_one,abs_mul,abs_of_pos hp,mul_comm] at ha
  exact (div_lt_iff₀ hp).mpr ha
#print axioms identityF
#print axioms lemma927
end
end TypicalBH
