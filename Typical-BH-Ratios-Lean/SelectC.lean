import Lemma63
import Packing
namespace TypicalBH
open Real Filter Torus Moments MeasureTheory
open scoped ComplexConjugate
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

theorem selectC {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
      ∃ z : Fin ⌈exp ((1-ε)*height m n)⌉₊ → T n, ∀ i j, i ≠ j →
        ‖Q (full m n) (z i / z j)‖ / (full m n).card ≤ 1/log m := by
  filter_upwards [lemma63 he] with m hm
  intro n hn
  let B := {u : T n | 1/log m < ‖Q (full m n) u‖ / (full m n).card}
  have hs : ∀ x, x ∉ B → x⁻¹ ∉ B := by
    intro x hx
    have hq : Q (full m n) x⁻¹ = conj (Q (full m n) x) := by
      simp only [Q, Pi.inv_apply, Circle.coe_inv_eq_conj, map_sum, map_prod, map_pow]
    change ¬1/log m < ‖Q (full m n) x⁻¹‖ / (full m n).card
    rw [hq, Complex.norm_conj]
    exact hx
  have hb := hm n hn
  rw [neg_mul] at hb
  obtain ⟨z,hz⟩ := Packing.greedySharp (μ n) B hs hb
  exact ⟨z,fun i j h => le_of_not_gt (hz i j h)⟩
#print axioms selectC
end
end TypicalBH
