import RosWeightedIncidenceTheorem
open Finset
namespace RosWeighted
noncomputable section

/-- A repeated list is the projection of a finite Cartesian product. -/
theorem balanced_projection (M l : ℕ) (hd : l ∣ M) :
    ∃ q : Fin M → Fin l, ∀ a, (univ.filter fun s => q s = a).card = M/l := by
  classical
  let e : Fin M ≃ Fin l × Fin (M/l) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_prod]
    exact (Nat.mul_div_cancel' hd).symm)
  let q := fun s => (e s).1
  refine ⟨q,fun a => ?_⟩
  rw [← Fintype.card_fin (M/l), ← card_univ]
  apply card_bij (fun s _ => (e s).2)
  · intro s hs
    exact mem_univ _
  · intro s hs t ht h
    apply e.injective
    exact Prod.ext ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) h
  · intro b hb
    refine ⟨e.symm (a,b),?_ ,?_⟩
    · simp [q]
    · simp

theorem balanced_perm {M l : ℕ} (q : Fin M → Fin l)
    (hq : ∀ a, (univ.filter fun s => q s = a).card = M/l)
    (π : Equiv.Perm (Fin M)) (a : Fin l) :
    (univ.filter fun s => q (π s) = a).card = M/l := by
  rw [← hq a]
  apply card_bij (fun s _ => π s)
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2⟩
  · intro s hs t ht h
    exact π.injective h
  · intro t ht
    refine ⟨π.symm t, ?_, by simp⟩
    simpa using (mem_filter.mp ht).2

theorem exists_outside_small_mass {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (E : Finset Ω) (h : RosUnion.mass E < 1) : ∃ x, x ∉ E := by
  by_contra! hn
  have he : E = univ := eq_univ_of_forall hn
  rw [he, RosUnion.mass, card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
  exact lt_irrefl _ h

/-- Existence formulation of the incidence estimate: no initially supplied
map or permutation is needed beyond the divisibility of the list lengths. -/
theorem RosenthalV48_incidence_maps (p d : ℝ) (hp : 2 < p) (hd : 0 < d) (hd1 : d < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ k0 : ℕ, 0 < k0 ∧
    ∀ (M J : ℕ), 0 < M → ∀ (l : Fin J → ℕ),
      (∀ j, 0 < l j) → (∀ j, l j ∣ M) → (∑ j, l j ≤ M) →
      ∃ q : (j : Fin J) → Fin M → Fin (l j),
        (∀ j a, (univ.filter fun s => q j s = a).card = M/l j) ∧
        ∀ k ≥ k0, ∀ A : (j : Fin J) → Finset (Fin (l j)),
          targetDensity A ≤ (2*(k:ℝ))^(1-d) →
          ((univ.filter fun s : Fin M => 2*k ≤
            (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
            C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
              (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ))) := by
  classical
  obtain ⟨C,hC,k0,hk0,H⟩ := RosenthalV48_incidence p d hp hd hd1
  refine ⟨C,hC,k0,hk0,?_⟩
  intro M J hM l hl hdiv hL
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  choose q hq using fun j => balanced_projection M (l j) (hdiv j)
  obtain ⟨E,hE,hgood⟩ := H M J hM l hl hdiv q hq hL
  obtain ⟨π,hπ⟩ := exists_outside_small_mass E (by linarith)
  refine ⟨fun j s => q j (π j s),fun j => balanced_perm (q j) (hq j) (π j),?_⟩
  intro k hk A hA
  simpa only [hitLists,liftedTarget,mem_filter,mem_univ,true_and] using hgood π hπ k hk A hA

#print axioms RosenthalV48_incidence_maps
end
end RosWeighted
