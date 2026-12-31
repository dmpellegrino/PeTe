import RosWeightedSlotMap
import RosWeightedGlobalBudget
open Finset
namespace RosWeighted
noncomputable section

theorem grouped_slots {n d : ℕ} (level : Fin n → Fin d) (size : Fin d → ℕ)
    (hs : ∀ e, 0 < size e) :
    ∃ J : ℕ, ∃ l : Fin J → ℕ, ∃ ι : Fin n ↪ (Σ j : Fin J, Fin (l j)),
      (∀ i, l (ι i).1 = size (level i)) ∧
      (∀ j, ∃ e, l j = size e) ∧
      ∀ r : ℝ, (∑ j, (l j:ℝ)^r) =
       ∑ e : Fin d, (⌈((univ.filter (fun i : Fin n => level i = e)).card:ℝ)/(size e:ℝ)⌉₊:ℝ)*(size e:ℝ)^r := by
  classical
  let b := fun e : Fin d => ⌈((univ.filter (fun i : Fin n => level i = e)).card:ℝ)/(size e:ℝ)⌉₊
  let D := Σ e : Fin d, Fin (b e)
  let J := Fintype.card D
  let eq := (Fintype.equivFin D).symm
  let l : Fin J → ℕ := fun j => size (eq j).1
  have hcount (e : Fin d) : Fintype.card {i : Fin n // level i = e} ≤ b e*size e := by
    rw [Fintype.card_subtype]
    have h := Nat.le_ceil (((univ.filter (fun i : Fin n => level i = e)).card:ℝ)/(size e:ℝ))
    have h' := (div_le_iff₀ (Nat.cast_pos.mpr (hs e))).mp h
    exact_mod_cast h'
  let emb (e : Fin d) : {i : Fin n // level i = e} ↪ (Σ _ : Fin (b e), Fin (size e)) :=
    (Fintype.equivFin _).toEmbedding.trans ((Fin.castLEEmb (hcount e)).trans
      (finProdFinEquiv.symm.toEmbedding.trans (Equiv.sigmaEquivProd (Fin (b e)) (Fin (size e))).symm.toEmbedding))
  let e1 : Fin n ↪ (Σ e : Fin d, Σ _ : Fin (b e), Fin (size e)) :=
    (Equiv.sigmaFiberEquiv level).symm.toEmbedding.trans
      (Function.Embedding.sigmaMap (Equiv.refl (Fin d)).toEmbedding emb)
  let e2 : (Σ e : Fin d, Σ _ : Fin (b e), Fin (size e)) ≃ (Σ a : D, Fin (size a.1)) :=
    (Equiv.sigmaAssoc (fun e (_ : Fin (b e)) => Fin (size e))).symm
  let e3 : (Σ j : Fin J, Fin (l j)) ≃ (Σ a : D, Fin (size a.1)) :=
    Equiv.sigmaCongrLeft (β := fun a : D => Fin (size a.1)) eq
  let ι := e1.trans (e2.toEmbedding.trans e3.symm.toEmbedding)
  refine ⟨J,l,ι,?_,?_,?_⟩
  · intro i
    change size (eq (ι i).1).1 = size (level i)
    have hh : e3 (ι i) = e2 (e1 i) := by
      change e3 (e3.symm (e2 (e1 i))) = _
      exact e3.apply_symm_apply _
    have hp := congrArg Sigma.fst hh
    change eq (ι i).1 = (e2 (e1 i)).1 at hp
    rw [hp]
    rfl
  · intro j; exact ⟨(eq j).1,rfl⟩
  · intro r
    change (∑ j, (size (eq j).1:ℝ)^r) = _
    rw [eq.sum_comp (fun a : D => (size a.1:ℝ)^r),Fintype.sum_sigma]
    simp [b,nsmul_eq_mul]

#print axioms grouped_slots
end
end RosWeighted
