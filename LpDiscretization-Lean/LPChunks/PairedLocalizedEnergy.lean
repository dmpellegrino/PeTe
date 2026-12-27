import LPChunks.PairedRecordEnergyIdentity
import LPChunks.PairedBandEnergy
import LPChunks.PairedHeightEnergy
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace PTPaired
open Finset

/-- The exact energy of a disjoint family is controlled by the
moment of the original coordinates in its support band. -/
theorem localized_disjoint_record_energy {C I : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I]
    (A : Finset C) (b : C → I → ℝ) (g z : I → ℝ)
    (H : Finset I) (p t B : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hB : 0 ≤ B)
    (hH : ∀ i ∈ H, t/4 ≤ |z i|)
    (hz : ∀ i ∉ H, g i = 0)
    (hb : ∀ i ∈ H, |g i| ≤ B)
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = g i) :
    (∑ r ∈ A, ∑ i, (b r i)^2) ≤
      ((∑ i ∈ H, |z i|^p)/(t/4)^p)*B^2 := by
  rw [PTGraphs.disjoint_record_energy_identity A b g hd hg]
  exact band_energy_from_count g H B
    ((∑ i ∈ H, |z i|^p)/(t/4)^p) hB hz hb
    (height_card_from_moment H z p t hp ht hH)

/-- Consecutive resolutions in Section 5, estimate (5.2).
No factor depending on the number of records is introduced. -/
theorem paired_localized_height_energy {C I : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I]
    (A : Finset C) (b : C → I → ℝ) (z x y : I → ℝ)
    (f : ℝ → ℝ) (p t tau L : ℝ)
    (hp : 0 < p) (ht : 0 < t) (htau : 0 ≤ tau) (hL : 0 ≤ L)
    (hsmall : 2*tau*t ≤ t/4)
    (hx : ∀ i, |x i-z i| ≤ tau*t)
    (hy : ∀ i, |y i-z i| ≤ 2*tau*t)
    (hf : ∀ r, f r ≠ 0 → t/2 ≤ |r| ∧ |r| ≤ 2*t)
    (hLip : ∀ a b, |f a-f b| ≤ L*|a-b|)
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = f (x i)-f (y i)) :
    let H := univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t)
    (∑ r ∈ A, ∑ i, (b r i)^2) ≤
      ((∑ i ∈ H, |z i|^p)/(t/4)^p)*(3*L*tau*t)^2 := by
  classical
  intro H
  let g : I → ℝ := fun i => f (x i)-f (y i)
  have hA : 0 ≤ 3*L*tau*t := by positivity
  have hx' (i : I) : |x i-z i| ≤ t/4 := by
    have h := mul_nonneg htau ht.le
    linarith only [hx i,hsmall,h]
  have hy' (i : I) : |y i-z i| ≤ t/4 := (hy i).trans hsmall
  have hz : ∀ i ∉ H, g i = 0 := by
    intro i hi
    by_contra hn
    apply hi
    exact mem_filter.mpr ⟨mem_univ i,
      paired_nonzero_height f (z i) (x i) (y i) t
        (hx' i) (hy' i) hf hn⟩
  have hb : ∀ i ∈ H, |g i| ≤ 3*L*tau*t := by
    intro i _
    exact paired_band_error f (z i) (x i) (y i) tau t L
      hL (hLip _ _) (hx i) (hy i)
  exact localized_disjoint_record_energy A b g z H p t (3*L*tau*t)
    hp ht hA (fun i hi => (mem_filter.mp hi).2.1) hz hb hd hg

/-- The initial resolution has no previous approximation.
Use the amplitude of the band function, not a fictitious
consecutive-resolution error. -/
theorem initial_localized_height_energy {C I : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I]
    (A : Finset C) (b : C → I → ℝ) (z x : I → ℝ)
    (f : ℝ → ℝ) (p t B : ℝ)
    (hp : 0 < p) (ht : 0 < t) (hB : 0 ≤ B)
    (hx : ∀ i, |x i-z i| ≤ t/4)
    (hf : ∀ r, f r ≠ 0 → t/2 ≤ |r| ∧ |r| ≤ 2*t)
    (hbound : ∀ r, |f r| ≤ B)
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = f (x i)) :
    let H := univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t)
    (∑ r ∈ A, ∑ i, (b r i)^2) ≤
      ((∑ i ∈ H, |z i|^p)/(t/4)^p)*B^2 := by
  classical
  intro H
  have hz : ∀ i ∉ H, f (x i) = 0 := by
    intro i hi
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ i,
      height_of_nonzero_approx (z i) (x i) t (hx i) (hf _ hn)⟩)
  exact localized_disjoint_record_energy A b (fun i => f (x i)) z H p t B
    hp ht hB (fun i hi => (mem_filter.mp hi).2.1) hz
    (fun i _ => hbound (x i)) hd hg

#print axioms localized_disjoint_record_energy
#print axioms paired_localized_height_energy
#print axioms initial_localized_height_energy

end PTPaired

