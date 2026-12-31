import RosWeightedFiniteMartingale
open Finset
namespace RosWeighted
noncomputable section
variable {Ω L : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype L] [DecidableEq L]

theorem fiberMean_coupling (label : Ω → L) (f : Ω → ℝ) (x y : Ω) (b : ℝ)
    (e : Ω ≃ Ω)
    (he : (univ.filter fun z => label z = label x).map e.toEmbedding =
      univ.filter (fun z => label z = label y))
    (hbound : ∀ z, label z = label x → |f z-f (e z)| ≤ b) :
    |fiberMean label f (label x)-fiberMean label f (label y)| ≤ b := by
  classical
  let S := univ.filter fun z => label z = label x
  have hS : S.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
  unfold fiberMean
  change |(∑ z ∈ S, f z)/(S.card:ℝ)-
    (∑ z ∈ univ.filter (fun z => label z = label y), f z)/((univ.filter (fun z => label z = label y)).card:ℝ)| ≤ b
  rw [← he,card_map,sum_map,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ∑ z ∈ S, |f z-f (e z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ S, b := sum_le_sum fun z hz => hbound z (mem_filter.mp hz).2
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem finite_coupled_exposure (N : ℕ) (label : ℕ → Ω → L) (f : Ω → ℝ) (b : ℕ → ℝ)
    (hfirst : ∀ x y, label 0 x = label 0 y)
    (hlast : ∀ x y, label N x = label N y → f x = f y)
    (href : ∀ n x y, label (n+1) x = label (n+1) y → label n x = label n y)
    (hb : ∀ n, 0 ≤ b n)
    (hcouple : ∀ n x y, label n x = label n y → ∃ e : Ω ≃ Ω,
      (univ.filter fun z => label (n+1) z = label (n+1) x).map e.toEmbedding =
        univ.filter (fun z => label (n+1) z = label (n+1) y) ∧
      ∀ z, label (n+1) z = label (n+1) x → |f z-f (e z)| ≤ b n)
    (B r : ℝ) (hB : 0 < B) (hr : 0 < r)
    (hbudget : ∑ n ∈ range N, (b n)^2 ≤ B) :
    RosUnion.mass (univ.filter fun x => r ≤ |f x-(∑ y : Ω, f y)/(Fintype.card Ω:ℝ)|) ≤
      2*Real.exp (-r^2/(2*B)) := by
  apply finite_exposure_azuma N label f b hfirst hlast href hb _ B r hB hr hbudget
  intro n x y hxy
  obtain ⟨e,he,hh⟩ := hcouple n x y hxy
  exact fiberMean_coupling (label (n+1)) f x y (b n) e he hh

#print axioms finite_coupled_exposure
end
end RosWeighted
