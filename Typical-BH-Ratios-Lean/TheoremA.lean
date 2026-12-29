import PairA
import ProductA
import SharpA
import JoinLaw
import SplitA

namespace TypicalBH
open MeasureTheory Filter Real Torus Radial
variable {n m : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

theorem theoremA (hm : 2 ≤ m) (hd : ∀ a : ↥Λ, ∑ i, a.val i = m) :
    sphereTail Λ m 1 ≤ constantA 600 * log m / (m:ℝ)^2 := by
  apply casesA Λ hm hd
  intro hn hr x
  have ht : 1 < Fintype.card ↥Λ := by rw [Fintype.card_coe]; omega
  letI := Fintype.one_lt_card_iff_nontrivial.mp ht
  have hp : 0 < m := by omega
  have h := twoCoordinates (Λ := Λ) hp
  simp only [Fintype.card_coe] at h
  obtain ⟨p,q,hpq,hc⟩ := h
  obtain ⟨Γ,hg,f,g,k,hf,fp,fq,ha,hi,hs⟩ := splitA p q hpq
  have hn' : (3:ℝ) ≤ Λ.card := by exact_mod_cast hn
  have ht' : 0 < (Γ.card:ℝ) := by linarith
  letI : Nonempty ↥Γ := Finset.nonempty_coe_sort.mpr
    (Finset.card_pos.mp (by exact_mod_cast ht'))
  refine ⟨pairLaw.real {u | ‖u.1 * u.2‖ ≤ x}, ?_, measureReal_le_one, pairTail⟩
  exact pairReduction hp hn hr p q (fun a r e => (hc a r e).1) hg f k hf fp fq ha
    (joinLaw f g (fun t => t p) (fun t => t q) hf hi hs)

theorem theoremAProduct {d : ℕ → ℕ} (S : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(S j)] (hd : ∀ j ≥ 2, ∀ a : ↥(S j), ∑ i, a.val i = j) :
    Measure.infinitePi (sphereLaw S)
      {x | ∀ᶠ m in atTop, sphereRatio m (x m) ≤ 1} = 1 := by
  apply productContractive S (C := constantA 600)
  · unfold constantA
    exact le_max_of_le_left (by norm_num)
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact theoremA (S m) hm (hd m hm)
#print axioms theoremA
#print axioms theoremAProduct
end TypicalBH

