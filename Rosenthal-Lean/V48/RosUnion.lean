import RosCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
namespace RosUnion
open Finset
variable {Ω X L : Type} [Fintype Ω] [DecidableEq Ω] 
 [Fintype X] [Fintype L] [DecidableEq L]

noncomputable def mass (E : Finset Ω) : ℝ := E.card / (Fintype.card Ω : ℝ)

lemma union_bound {ι : Type} (s : Finset ι) (f : ι → Finset Ω) (u : ℝ)
    (hf : ∀ i ∈ s, mass (f i) ≤ u) : mass (s.biUnion f) ≤ s.card * u := by
  have h : ((s.biUnion f).card : ℝ) ≤ ∑ i ∈ s, ((f i).card : ℝ) := by
    exact_mod_cast (card_biUnion_le (s := s) (t := f))
  unfold mass at *
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  rw [div_eq_mul_inv, Finset.sum_mul]
  simpa [div_eq_mul_inv] using Finset.sum_le_sum hf

variable (B : Ω → Finset X → ℕ → Finset L)
def risk (a r h : ℕ) : Finset Ω :=
  (univ.powersetCard a).biUnion fun A : Finset X =>
    (univ.powersetCard h).biUnion fun H : Finset L =>
      univ.filter fun π => H ⊆ B π A r

lemma risk_bound (a r h : ℕ) (u : ℝ)
    (hf : ∀ A : Finset X, A.card = a → ∀ H : Finset L, H.card = h →
      mass (univ.filter fun π => H ⊆ B π A r) ≤ u) :
    mass (risk B a r h) ≤ (Nat.choose (Fintype.card X) a : ℝ) *
       ((Nat.choose (Fintype.card L) h : ℝ) * u) := by
  unfold risk
  simp only [← card_univ, ← card_powersetCard]
  apply union_bound
  intro A ha
  apply union_bound
  intro H hh
  exact hf A (mem_powersetCard.mp ha).2 H (mem_powersetCard.mp hh).2

theorem simultaneous [Nonempty Ω] (P : Finset (ℕ × ℕ)) (h : ℕ → ℕ → ℕ) (δ : ℝ)
    (hδ : P.card * δ < 1)
    (hb : ∀ t ∈ P, mass (risk B t.1 t.2 (h t.1 t.2)) ≤ δ) :
    ∃ π : Ω, ∀ A : Finset X, ∀ r, (A.card,r) ∈ P → (B π A r).card < h A.card r := by
  let f := fun t : ℕ × ℕ => risk B t.1 t.2 (h t.1 t.2)
  have hs : mass (P.biUnion f) < 1 := lt_of_le_of_lt (union_bound P f δ hb) hδ
  have hn : P.biUnion f ≠ univ := by
    intro he
    have hp : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [he, mass, card_univ, div_self hp.ne'] at hs
    exact lt_irrefl _ hs
  have hex : ∃ π, π ∉ P.biUnion f := by
    by_contra! he
    exact hn (eq_univ_of_forall he)
  obtain ⟨π,hπ⟩ := hex
  refine ⟨π, ?_⟩
  intro A r hr
  by_contra! hbad
  obtain ⟨H, hH, hc⟩ := Finset.exists_subset_card_eq hbad
  exact hπ (mem_biUnion.mpr ⟨(A.card,r),hr,mem_biUnion.mpr
    ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_biUnion.mpr
      ⟨H,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,mem_filter.mpr ⟨mem_univ _,hH⟩⟩⟩⟩)
end RosUnion
