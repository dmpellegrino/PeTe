import Ratios
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

namespace TypicalBH
noncomputable section

def full (m n : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.map ((Sym.equivNatSumOfFintype (Fin n) m).toEmbedding.trans
    (Function.Embedding.subtype _))

@[simp] theorem mem_full {m n : ℕ} {α : Fin n → ℕ} :
    α ∈ full m n ↔ ∑ i, α i = m := by
  rw [full, Finset.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact (Sym.equivNatSumOfFintype (Fin n) m s).property
  · intro h
    let e := Sym.equivNatSumOfFintype (Fin n) m
    exact ⟨e.symm ⟨α,h⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨α,h⟩)⟩

theorem full_card (m n : ℕ) (_hn : 0 < n) :
    (full m n).card = Nat.choose (m+n-1) m := by
  rw [full, Finset.card_map, Finset.card_univ, Sym.card_sym_eq_choose,
    Fintype.card_fin, Nat.add_comm n m]

instance full_nonempty (m n : ℕ) [NeZero n] : Nonempty ↥(full m n) := by
  have hn := NeZero.pos n
  apply Finset.Nonempty.to_subtype
  rw [← Finset.card_pos, full_card m n hn]
  exact Nat.choose_pos (by omega)

#print axioms mem_full
#print axioms full_card
#print axioms full_nonempty
end
end TypicalBH

