module
public import APSS_ConnectedComponents
public import Mathlib.Order.Interval.Finset.Nat
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 800000

/-- Components indexed by their column level. The finite set U may omit zeros. -/
@[expose] noncomputable def levelComponents {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ) :
    Finset (Σ _ : ℕ, Finset (Fin n)) :=
  L.sigma fun l => supportComponents (columnNeighbors B) (U.filter fun j => lx j = l)

/-- Rows in a component's near window, which actually meet the component. -/
@[expose] noncomputable def nearRows {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (ly : Fin m → ℕ) (H : ℕ) (S : Σ _ : ℕ, Finset (Fin n)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => S.1 ≤ ly i ∧ ly i ≤ S.1+H ∧
    ∃ j ∈ S.2, B i j ≠ 0

/-- An individual row is in at most H+1 near windows, since the component
at any given level touching that row is unique. -/
theorem nearRows_incidence_card {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (ly : Fin m → ℕ) (H : ℕ) (i : Fin m) :
    ((levelComponents B U lx L).filter fun S => i ∈ nearRows B ly H S).card ≤ H+1 := by
  classical
  let F := (levelComponents B U lx L).filter fun S => i ∈ nearRows B ly H S
  let R := Finset.Icc (ly i-H) (ly i)
  have hmaps : ∀ S ∈ F, S.1 ∈ R := by
    intro S hS
    have H' := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).2).2
    exact Finset.mem_Icc.mpr ⟨by omega, H'.1⟩
  have hinj : Set.InjOn (fun S : Σ _ : ℕ, Finset (Fin n) => S.1) (↑F) := by
    rintro ⟨l,S⟩ hS ⟨d,T⟩ hT hl
    change l = d at hl
    subst d
    have hS₁ := Finset.mem_sigma.mp (Finset.mem_filter.mp hS).1
    have hT₁ := Finset.mem_sigma.mp (Finset.mem_filter.mp hT).1
    have hS₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).2).2
    have hT₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).2).2
    have he := matrix_components_row_unique B (U.filter fun j => lx j = l)
      hS₁.2 hT₁.2 i hS₂.2.2 hT₂.2.2
    change S = T at he
    subst T
    rfl
  have hc : F.card ≤ R.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hR : R.card ≤ H+1 := by
    simp only [R,Nat.card_Icc]
    omega
  exact hc.trans hR

/-- The weighted row-multiplicity inequality used in the near-scale part of
the connected mass lemma. -/
theorem nearRows_weighted_mass {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (ly : Fin m → ℕ) (H : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ S ∈ levelComponents B U lx L, ∑ i ∈ nearRows B ly H S, w i ≤
      (H+1:ℕ)*(∑ i, w i) := by
  classical
  simp only [nearRows,Finset.sum_filter]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (∑ S ∈ levelComponents B U lx L,
      if S.1 ≤ ly i ∧ ly i ≤ S.1+H ∧ (∃ j ∈ S.2, B i j ≠ 0) then w i else 0) =
      (( (levelComponents B U lx L).filter fun S => i ∈ nearRows B ly H S).card : ℝ) * w i := by
    rw [← Finset.sum_filter]
    simp only [nearRows,Finset.mem_filter,Finset.mem_univ,true_and,Finset.sum_const,nsmul_eq_mul]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (hw i)
  exact_mod_cast nearRows_incidence_card B U lx L ly H i

/-- The components across all occupied levels partition the column mass. -/
theorem levelComponents_mass {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) (lx : Fin n → ℕ) (L : Finset ℕ)
    (hL : ∀ j ∈ U, lx j ∈ L) (w : Fin n → ℝ) :
    ∑ S ∈ levelComponents B U lx L, ∑ j ∈ S.2, w j = ∑ j ∈ U, w j := by
  classical
  unfold levelComponents
  rw [Finset.sum_sigma]
  calc
    _ = ∑ l ∈ L, ∑ j ∈ U.filter (fun j => lx j = l), w j := by
      apply Finset.sum_congr rfl
      intro l _
      exact components_sum _ _ (columnNeighbors_symm B) w
    _ = _ := Finset.sum_fiberwise_of_maps_to hL w

#print axioms nearRows_incidence_card
#print axioms nearRows_weighted_mass
#print axioms levelComponents_mass
end APSS
