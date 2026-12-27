import LPChunks.Main06
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- The squared Euclidean distance in one row/level slot. -/
noncomputable def balanceDistance {d : ℕ} (b x : Fin d → ℝ) : ℝ :=
  ∑ l, (b l - x l)^2

/-- Replacing just one projected vector by another admissible vector
preserves all the joint constraints. -/
theorem balance_replace_feasible {M d : ℕ} {ι : Type*} [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (Q L : ι → ℝ) (R : ℝ)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (i : ι) (x : Fin d → ℝ)
    (hx : (∑ l, (x l)^2) ≤ (L i)^2)
    (hm : (∑ j : Fin M,
      |z.1 j * (∑ l : Fin d, a j l * x l)| ^ Q i) ≤ (L i * R) ^ Q i) :
    (z.1, Function.update z.2 i x) ∈ balanceFeasible a Q L R := by
  refine ⟨hz.1, fun k => ?_⟩
  by_cases h : k = i
  · subst k
    constructor
    · simpa using hx
    · simpa [balanceMoment] using hm
  · constructor
    · simpa [Function.update_of_ne h] using (hz.2 k).1
    · simpa [balanceMoment, Function.update_of_ne h] using (hz.2 k).2

/-- At a joint minimum, each slot independently minimizes its squared
distance with the parameter theta fixed. This eliminates the apparent
extra freedom introduced by joint minimization. -/
theorem balance_component_min {M d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha D : ℝ) (ha : 0 < alpha)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z)
    (i : ι) (x : Fin d → ℝ)
    (hx : (∑ l, (x l)^2) ≤ (L i)^2)
    (hm : (∑ j : Fin M,
      |z.1 j * (∑ l : Fin d, a j l * x l)| ^ Q i) ≤ (L i * R) ^ Q i) :
    balanceDistance (target i) (z.2 i) ≤ balanceDistance (target i) x := by
  let w : (Fin M → ℝ) × (ι → Fin d → ℝ) := (z.1, Function.update z.2 i x)
  have hw : w ∈ balanceFeasible a Q L R :=
    balance_replace_feasible a Q L R z hz i x hx hm
  have h := hmin hw
  let S : Finset ι := Finset.univ.erase i
  have hS : (∑ k ∈ S, balanceDistance (target k) (w.2 k)) =
      ∑ k ∈ S, balanceDistance (target k) (z.2 k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [w, Function.update_of_ne hki]
  have hzsum : (∑ k, balanceDistance (target k) (z.2 k)) =
      (∑ k ∈ S, balanceDistance (target k) (z.2 k)) +
        balanceDistance (target i) (z.2 i) := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hwsum : (∑ k, balanceDistance (target k) (w.2 k)) =
      (∑ k ∈ S, balanceDistance (target k) (z.2 k)) +
        balanceDistance (target i) x := by
    calc
      _ = (∑ k ∈ S, balanceDistance (target k) (w.2 k)) +
          balanceDistance (target i) (w.2 i) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ = _ := by rw [hS]; simp [w]
  change alpha * (∑ k, balanceDistance (target k) (z.2 k)) +
      D * (∑ j, (1 - z.1 j)) ≤
    alpha * (∑ k, balanceDistance (target k) (w.2 k)) +
      D * (∑ j, (1 - z.1 j)) at h
  rw [hzsum, hwsum] at h
  apply (mul_le_mul_left ha).mp
  linarith only [h]

/-- Squared-distance comparison with the zero vector, which is feasible
for every row/level constraint of positive exponent. -/
theorem balance_component_zero_bound {M d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : Fin M → Fin d → ℝ) (target : ι → Fin d → ℝ)
    (Q L : ι → ℝ) (R alpha D : ℝ) (ha : 0 < alpha)
    (hQ : ∀ i, 0 < Q i) (hL : ∀ i, 0 ≤ L i) (hR : 0 ≤ R)
    (z : (Fin M → ℝ) × (ι → Fin d → ℝ))
    (hz : z ∈ balanceFeasible a Q L R)
    (hmin : IsMinOn (balanceObjective target alpha D) (balanceFeasible a Q L R) z)
    (i : ι) :
    balanceDistance (target i) (z.2 i) ≤ ∑ l, (target i l)^2 := by
  have hx : (∑ l : Fin d, ((0 : Fin d → ℝ) l)^2) ≤ (L i)^2 := by
    simpa using sq_nonneg (L i)
  have hm : (∑ j : Fin M,
      |z.1 j * (∑ l : Fin d, a j l * (0 : ℝ))| ^ Q i) ≤ (L i * R) ^ Q i := by
    simpa [Real.zero_rpow (ne_of_gt (hQ i))] using
      (Real.rpow_nonneg (mul_nonneg (hL i) hR) (Q i))
  have h := balance_component_min a target Q L R alpha D ha z hz hmin i
    (0 : Fin d → ℝ) hx hm
  simpa [balanceDistance] using h

#print axioms balance_replace_feasible
#print axioms balance_component_min
#print axioms balance_component_zero_bound

end PTInterlace

