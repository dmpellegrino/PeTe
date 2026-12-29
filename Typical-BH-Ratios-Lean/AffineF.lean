import GaugeF
namespace TypicalBH
open Torus Finset
variable {m d : ℕ}

private lemma coordAffineF {n : ℕ} (a : ↥(supportF m n) → ℂ)
    (z : Circle → T (m*n)) (p : Fin (m*n)) (hp : ∀ u, z u p = u)
    (hz : ∀ u j, j ≠ p → z u j = z 1 j) :
    ∃ A B : ℂ, ∀ u : Circle, poly _ a (z u) = A+B*(u:ℂ) := by
  let c := fun α : ↥(supportF m n) => a α *
    ∏ j ∈ univ.erase p, (z 1 j : ℂ)^α.val j
  refine ⟨∑ α, if α.val p = 0 then c α else 0,
    ∑ α, if α.val p = 0 then 0 else c α, ?_⟩
  intro u
  unfold poly
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro α _
  have h01 : α.val p = 0 ∨ α.val p = 1 := by
    obtain ⟨s,rfl⟩ := (equivF m n).surjective α
    rw [equivF_val]
    unfold expF
    split <;> simp
  have he : ∏ j ∈ univ.erase p, (z u j : ℂ)^α.val j =
      ∏ j ∈ univ.erase p, (z 1 j : ℂ)^α.val j := by
    apply prod_congr rfl
    intro j hj
    rw [hz u j (mem_erase.mp hj).1]
  rw [← prod_erase_mul _ _ (mem_univ p), he, hp]
  rcases h01 with h|h <;> simp [c,h,mul_assoc]

theorem affineF (a : ↥(supportF m (d+1)) → ℂ) (y : CoordF m d → Circle) (k : CoordF m d) :
    ∃ A B : ℂ, ∀ u : Circle, poly _ a (gaugeF (Function.update y k u)) = A+B*(u:ℂ) := by
  refine coordAffineF a (fun u => gaugeF (Function.update y k u))
    (finProdFinEquiv (k.1,k.2.succ)) ?_ ?_
  · intro u
    simp [gaugeF]
  · intro u p
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := d+1)).surjective p
    intro h
    cases j using Fin.cases with
    | zero => simp [gaugeF]
    | succ j =>
      have hne : (i,j) ≠ k := by
        intro he
        subst k
        exact h rfl
      simp [gaugeF,Function.update_of_ne hne]

#print axioms affineF
end TypicalBH
