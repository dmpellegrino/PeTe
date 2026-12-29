import ChainBase
import ChainLimit
namespace TypicalBH
open Real MeasureTheory Radial Torus

theorem chainCover {d : ℕ} (m : ℕ) {r B s : ℝ} (hr : 0 < r) (hb : 0 ≤ B)
    (G : ℕ → Finset (BoxC d))
    (hg : ∀ k : ℕ, ∀ θ : BoxC d, ∃ φ ∈ G k, ∀ i, |(θ i).val - (φ i).val| ≤ r*(1/2:ℝ)^k)
    (a : Coeff (full m (d+1))) (h0 : ∀ θ ∈ G 0, ‖boxField θ a‖ ≤ s)
    (hi : ∀ k : ℕ, ∀ θ ∈ G k, ∀ φ ∈ G (k+1),
      (∀ i, |(φ i).val - (θ i).val| ≤ 2*r*(1/2:ℝ)^k) →
      ‖boxField φ a - boxField θ a‖ ≤ B*(3/4:ℝ)^k) :
    supDisc (full m (d+1)) (coeffs a) / √((full m (d+1)).card:ℝ) ≤ s + 4*B := by
  rw [← boxSup a]
  let _ : Nonempty (BoxC d) := ⟨fun _ => ⟨0, le_rfl, by positivity⟩⟩
  apply ciSup_le
  intro θ
  choose p hp hd using fun k => hg k θ
  have hstep (k : ℕ) :
      ‖boxField (p (k+1)) a - boxField (p k) a‖ ≤ B * (3/4:ℝ)^k := by
    apply hi k _ (hp k) _ (hp (k+1))
    intro i
    refine (abs_sub_le _ (θ i).val _).trans ?_
    rw [abs_sub_comm ((p (k+1) i).val)]
    refine (add_le_add (hd (k+1) i) (hd k i)).trans ?_
    rw [pow_succ]
    linarith [show 0 ≤ r * (1/2:ℝ)^k by positivity]
  have hlim := chainLimit _ (boxContinuous a) θ p hr hd hb hstep
  calc
    _ ≤ ‖boxField θ a - boxField (p 0) a‖ + ‖boxField (p 0) a‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 4*B + s := add_le_add hlim (h0 _ (hp 0))
    _ = _ := add_comm _ _

#print axioms chainCover
end TypicalBH

