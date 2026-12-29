import ChainStep
import ChainCover
namespace TypicalBH
open Real MeasureTheory Radial Torus
theorem chainSup {d : ℕ} (m : ℕ) {r L J s : ℝ} (ha : 0 < meshFactor m d)
    (hr : 0 < r) (hd : (d:ℝ) ≤ L) (hl : 1 ≤ L) (hj : J ≤ L)
    (hc : (((⌈2*π/r⌉₊+1)^d : ℕ):ℝ) ≤ exp J) (hs : 0 ≤ s) :
    (gaussian (Coeff (full m (d+1)))).real
      {a | s + 32*meshFactor m d*r*√L <
        supDisc (full m (d+1)) (coeffs a) / √((full m (d+1)).card:ℝ)} ≤
      exp (J-s^2) + 2*exp (-L) := by
  have hn (k : ℕ) := gridC d (show 0 < r*(1/2:ℝ)^k by positivity)
  choose G hG using hn
  let E := fun k : ℕ => {a : Coeff (full m (d+1)) | ∃ θ ∈ G k, ∃ φ ∈ G (k+1),
    (∀ i, |(φ i).val - (θ i).val| ≤ 2*r*(1/2:ℝ)^k) ∧
    8*meshFactor m d*r*√L*(3/4:ℝ)^k < ‖boxField φ a - boxField θ a‖}
  let F := {a : Coeff (full m (d+1)) | ∃ θ ∈ G 0, s < ‖boxField θ a‖}
  let μ := gaussian (Coeff (full m (d+1)))
  have hE : μ.real (⋃ k, E k) ≤ 2*exp (-L) := by
    apply geometricUnion _ (exp_pos _).le
    intro k
    exact chainStep m ha hr hd hl (hc.trans (exp_le_exp.mpr hj)) k G (fun j => (hG j).1)
  have hF : μ.real F ≤ exp (J-s^2) := by
    refine (netTailC m (G 0) hs).trans ?_
    rw [sub_eq_add_neg, exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine le_trans ?_ hc
    exact_mod_cast (show (G 0).card ≤ (⌈2*π/r⌉₊+1)^d by simpa using (hG 0).1)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le F (⋃ k, E k)).trans (add_le_add hF hE))
  intro a h
  by_contra he
  have h0 : ∀ θ ∈ G 0, ‖boxField θ a‖ ≤ s :=
    fun θ hθ => le_of_not_gt fun ht => he (.inl ⟨θ,hθ,ht⟩)
  have ht := chainCover m hr (show 0 ≤ 8*meshFactor m d*r*√L by positivity)
    G (fun j => (hG j).2) a h0 (by
      intro k θ hθ φ hφ hi
      exact le_of_not_gt fun hh => he (.inr (Set.mem_iUnion.mpr ⟨k,θ,hθ,φ,hφ,hi,hh⟩)))
  rw [show s + 4*(8*meshFactor m d*r*√L) = s + 32*meshFactor m d*r*√L by ring] at ht
  exact (not_lt_of_ge ht) h
#print axioms chainSup
end TypicalBH

