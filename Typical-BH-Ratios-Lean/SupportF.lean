import Ratios
namespace TypicalBH
open Finset

def expF {m n : ℕ} (s : Fin m → Fin n) (j : Fin (m*n)) : ℕ :=
  if (finProdFinEquiv.symm j).2 = s (finProdFinEquiv.symm j).1 then 1 else 0

theorem injExpF {m n : ℕ} : Function.Injective (expF (m := m) (n := n)) := by
  intro s t he
  funext i
  have h := congrFun he (finProdFinEquiv (i,s i))
  by_contra hne
  simp [expF,hne] at h

noncomputable def supportF (m n : ℕ) : Finset (Fin (m*n) → ℕ) :=
  Finset.univ.map (⟨expF, injExpF⟩ : (Fin m → Fin n) ↪ (Fin (m*n) → ℕ))

@[simp] theorem cardF (m n : ℕ) : (supportF m n).card = n^m := by
  simp [supportF]

instance supportF_nonempty (m n : ℕ) [NeZero n] : Nonempty ↥(supportF m n) := by
  apply Finset.Nonempty.to_subtype
  rw [← card_pos, cardF]
  exact pow_pos (NeZero.pos n) _

noncomputable def equivF (m n : ℕ) : (Fin m → Fin n) ≃ ↥(supportF m n) :=
  Equiv.ofBijective (fun s => ⟨expF s, mem_map.mpr ⟨s, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => injExpF (congrArg Subtype.val h), by
      intro a
      obtain ⟨s,_,hs⟩ := mem_map.mp a.property
      exact ⟨s,Subtype.ext hs⟩⟩

@[simp] theorem equivF_val {m n : ℕ} (s : Fin m → Fin n) :
    (equivF m n s).val = expF s := rfl

theorem monomialF {m n : ℕ} (s : Fin m → Fin n) (x : Fin (m*n) → ℂ) :
    (∏ j, x j ^ expF s j) = ∏ i, x (finProdFinEquiv (i,s i)) := by
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  simp [expF]

#print axioms cardF
#print axioms supportF_nonempty
#print axioms equivF_val
#print axioms monomialF
end TypicalBH
