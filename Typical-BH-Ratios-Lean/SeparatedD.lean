import SwapD
import EdgeD
import SignPackD
import SlepianD
namespace TypicalBH
open MeasureTheory Real Radial Filter Finset

theorem separatedD :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 0 < m →
    (gaussian (VecD m n)).real
      {a | realSupD (√2 • a) / √((full m n).card:ℝ) ≤ r*√n} ≤ ε := by
  obtain ⟨c,hc,hpack⟩ := signPackD
  obtain ⟨r,hr,hsl⟩ := slepianD hc
  refine ⟨r,hr,?_⟩
  intro ε he
  filter_upwards [hpack,hsl ε he,eventually_gt_atTop 0] with n hz hs hn
  intro m hm
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := hz
  have hcov (i j : Fin ⌈exp (c*n)⌉₊) (hij : i ≠ j) :
      inner ℝ (unitD m (z i)) (unitD m (z j)) ≤ 4/5 := by
    apply unitCovD
    refine edgeD hm hn _ (fun a => by rw [abs_mul,absChiD,absChiD,one_mul]) ?_
    intro a k _
    refine ⟨_,hz i j hij (!(decide (z i k = z j k))),?_⟩
    intro l hl b h
    exact swapD (z i) (z j) k l (mem_filter.mp hl).2 a.val b.val h
  have h := hs _ (fun i => unitD m (z i)) (fun i => unitNormD _ _) hcov
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
  intro a ha i
  exact (vertexEvalD (z i) a).trans ha
#print axioms separatedD
end TypicalBH
