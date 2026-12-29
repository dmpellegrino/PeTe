import PackingF
import UpperF
import NumeratorF
namespace TypicalBH
open Real MeasureTheory Filter Topology Torus Radial
noncomputable section

theorem theoremF {n : ℕ} (hn : 2 ≤ n) :
    scaledLimit (d := fun m => m*n) (fun m => supportF m n)
      (fun m => √((m:ℝ)*log m)) (√(2*(n:ℝ)/(n-1))) := by
  cases n with
  | zero => omega
  | succ d => exact fromGridsF hn (packF (by omega)) (upperGridF (by omega))

def multilinearRatioF {m n : ℕ} (a : Coeff (supportF m n)) :=
  normF a / (⨆ x : Fin m → Fin n → Disc, ‖∑ s : Fin m → Fin n,
    a (equivF m n s) * ∏ i, (x i (s i) : ℂ)‖)

theorem ratioEqF {m n : ℕ} (a : S (Coeff (supportF m n))) :
    sphereRatio m a = multilinearRatioF a.val := by
  unfold sphereRatio ratio multilinearRatioF normF
  rw [supF,← Equiv.sum_comp (equivF m n) (fun i => ‖coeffs a.val i‖ ^ (2*(m:ℝ)/(m+1)))]
  rfl

theorem equation110 {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun m : ℕ =>
      (uniformSphere (volume : Measure (Coeff (supportF m n)))).real
        {a | ε < |√((m:ℝ)*log m) * multilinearRatioF a.val - √(2*(n:ℝ)/(n-1))|})
      atTop (𝓝 0) := by
  have h := theoremF hn ε he
  simp_rw [ratioEqF] at h
  exact h
#print axioms theoremF
#print axioms ratioEqF
#print axioms equation110
end
end TypicalBH
