import RosWeightedHitBound
open Finset
namespace RosWeighted

/-- Pull a target set back to the repeated list of length M. -/
def liftedTarget {M l : ℕ} (q : Fin M → Fin l) (A : Finset (Fin l)) : Finset (Fin M) :=
  univ.filter fun s => q s ∈ A

theorem liftedTarget_card {M l : ℕ} (q : Fin M → Fin l)
    (hq : ∀ a, (univ.filter fun s => q s = a).card = M/l)
    (A : Finset (Fin l)) : (liftedTarget q A).card = A.card * (M/l) := by
  classical
  have hf : (∑ a ∈ A, ∑ s ∈ (univ : Finset (Fin M)).filter (fun s => q s = a), (1 : ℕ)) =
      ∑ s ∈ liftedTarget q A, (1 : ℕ) := by
    exact sum_fiberwise_eq_sum_filter univ A q (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, hq] at hf
  simpa using hf.symm

theorem liftedTarget_density {M l : ℕ} (hM : 0 < M) (hl : 0 < l) (hd : l ∣ M)
    (q : Fin M → Fin l) (hq : ∀ a, (univ.filter fun s => q s = a).card = M/l)
    (A : Finset (Fin l)) : ((liftedTarget q A).card : ℝ) / M = (A.card : ℝ) / l := by
  rw [liftedTarget_card q hq, Nat.cast_mul,
    Nat.cast_div hd (Nat.cast_ne_zero.mpr hl.ne')]
  field_simp [Nat.cast_ne_zero.mpr hM.ne', Nat.cast_ne_zero.mpr hl.ne']
  <;> ring

/-- Fixed-row incidence bound for permutations of repeated balanced lists,
with the exact densities |A_j|/l_j appearing in V48. -/
theorem repeated_incidence_mass {M J : ℕ} (hM : 0 < M) (l : Fin J → ℕ)
    (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (hq : ∀ j a, (univ.filter fun s => q j s = a).card = M/l j)
    (A : (j : Fin J) → Finset (Fin (l j))) (H : Finset (Fin M))
    (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : ∑ j, ((A j).card : ℝ) / l j ≤ u) :
    letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    RosUnion.mass (incidenceEvent H (fun j => liftedTarget (q j) (A j)) k) ≤
      (Real.exp 1 * u / k)^(k * H.card) := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  apply incidence_mass_exp H _ k hk u
  simpa only [Fintype.card_fin, liftedTarget_density hM (hl _) (hd _) _ (hq _) _] using hu

#print axioms repeated_incidence_mass
end RosWeighted
