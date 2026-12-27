import LPChunks.LayerEncoding
import LPChunks.PairedCommonColoring

open scoped BigOperators

namespace PTPairedGrid
open Finset

noncomputable def pgm_pairBase {n : ℕ} (X Y : Fin n → ℝ) (K D : ℕ) (j : Fin n) : ℝ :=
  max (max (X j) (Y j)) (Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))))

noncomputable def pgm_pairCharge {n : ℕ} (X Y : Fin n → ℝ) (K D : ℕ)
    (w : ℝ) (j : Fin n) : ℝ :=
  max (2*pgm_pairBase X Y K D j) (-Real.log w)

theorem pgm_profile_mass_mono {I J : Type*} [Fintype J]
    (F : Finset (PTGraphs.ProfiledRecord I J)) (X Y : J → ℝ)
    (h : ∀ j, X j ≤ Y j) :
    (∑ r ∈ F, Real.exp (-pgm_profileCost Y r.2)) ≤
      ∑ r ∈ F, Real.exp (-pgm_profileCost X r.2) := by
  apply sum_le_sum
  intro r _
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  unfold pgm_profileCost
  exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg _))

/-- The mass of the actual merged dictionary follows from the two
pre-merge dictionaries with the charge used by the common coloring. -/
theorem pgm_actual_paired_dictionary_mass {I : Type*} [Fintype I] {n : ℕ}
    (F G : I → Finset (PTGraphs.ProfiledRecord I (Fin n))) (f : ℝ → ℝ)
    (K D : ℕ) (X Y : Fin n → ℝ) (w : ℝ)
    (hF : ∀ i, ∑ r ∈ F i, Real.exp (-pgm_profileCost X r.2) ≤ 1)
    (hG : ∀ i, ∑ r ∈ G i, Real.exp (-pgm_profileCost Y r.2) ≤ 1)
    (hnF : ∀ i, ∀ r ∈ F i, r.2 ≠ 0)
    (hnG : ∀ i, ∀ r ∈ G i, r.2 ≠ 0) (i : I) :
    (∑ r ∈ PTGraphs.pairedRootedDictionary F G f K D i,
      Real.exp (-pgm_profileCost (pgm_pairCharge X Y K D w) r.2)) ≤ 1 := by
  let U := pgm_pairBase X Y K D
  have hX (j : Fin n) : X j ≤ U j :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hY (j : Fin n) : Y j ≤ U j :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hhF (i : I) : (∑ r ∈ F i, Real.exp (-PTGraphs.layerCost U r.2)) ≤ 1 :=
    (pgm_profile_mass_mono (F i) X U hX).trans (hF i)
  have hhG (i : I) : (∑ r ∈ G i, Real.exp (-PTGraphs.layerCost U r.2)) ≤ 1 :=
    (pgm_profile_mass_mono (G i) Y U hY).trans (hG i)
  have hm := PTGraphs.paired_rooted_dictionary_mass F G f K D U hhF hhG hnF hnG
    (fun j => le_max_right _ _) i
  have hL (j : Fin n) : (2*U j) ≤ pgm_pairCharge X Y K D w j :=
    le_max_left _ _
  have h := pgm_profile_mass_mono (PTGraphs.pairedRootedDictionary F G f K D i)
    (fun j => 2*U j) (pgm_pairCharge X Y K D w) hL
  refine h.trans ?_
  have hU : (2 • U) = (fun j => 2*U j) := by
    funext j
    simp only [two_smul, Pi.add_apply, two_mul]
  change (∑ r ∈ PTGraphs.pairedRootedDictionary F G f K D i,
    Real.exp (-pgm_profileCost (2 • U) r.2)) ≤ 1 at hm
  rw [hU] at hm
  exact hm

/-- One coloring simultaneously controls the actual dictionaries made
by merging the two successive resolution dictionaries. -/
theorem pgm_coloring_paired_dictionaries {C : Type*} [Fintype C]
    {M n : ℕ} (l v : ℕ) (hn : 0 < n)
    (F G : Fin l × Fin v → Fin M → Finset (PTGraphs.ProfiledRecord (Fin M) (Fin n)))
    (f : Fin l × Fin v → ℝ → ℝ) (K D : Fin l × Fin v → ℕ)
    (X Y : Fin l × Fin v → Fin n → ℝ)
    (S : Finset (Fin M)) (u : C → Fin M → ℝ)
    (hF : ∀ b i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (X b) r.2) ≤ 1)
    (hG : ∀ b i, ∑ r ∈ G b i, Real.exp (-pgm_profileCost (Y b) r.2) ≤ 1)
    (hnF : ∀ b i, ∀ r ∈ F b i, r.2 ≠ 0)
    (hnG : ∀ b i, ∀ r ∈ G b i, r.2 ≠ 0)
    (hcost : (Fintype.card C:ℝ) ≤ (M:ℝ)/128)
    (hmask : ((univ \ S).card:ℝ) ≤ (M:ℝ)/128) :
    let L := fun b => pgm_pairCharge (X b) (Y b) (K b) (D b) (pgm_gridDiscard n b)
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ c, (∑ i, w i*u c i) = ∑ i, u c i) ∧
      (∀ i ∉ S, w i = 1) ∧
      ∀ b i r, r ∈ PTGraphs.pairedRootedDictionary (F b) (G b) (f b) (K b) (D b) i →
      r.2 ≠ 0 →
        |∑ j, (w j-1)*r.1 j| ≤
          Real.sqrt (32*∑ j, (r.2 j:ℝ)*L b j)*Real.sqrt (∑ j, (r.1 j)^2) := by
  intro L
  let H := fun b i => PTGraphs.pairedRootedDictionary (F b) (G b) (f b) (K b) (D b) i
  have hL (b : Fin l × Fin v) (j : Fin n) :
      -Real.log (pgm_gridDiscard n b) ≤ L b j := le_max_right _ _
  have hH (b : Fin l × Fin v) (i : Fin M) :
      (∑ r ∈ H b i, Real.exp (-pgm_profileCost (L b) r.2)) ≤ 1 :=
    pgm_actual_paired_dictionary_mass (F b) (G b) (f b) (K b) (D b)
      (X b) (Y b) (pgm_gridDiscard n b) (hF b) (hG b) (hnF b) (hnG b) i
  exact pgm_common_grid_coloring l v hn H L S u hL hH hcost hmask

#print axioms pgm_profile_mass_mono
#print axioms pgm_actual_paired_dictionary_mass
#print axioms pgm_coloring_paired_dictionaries

end PTPairedGrid

