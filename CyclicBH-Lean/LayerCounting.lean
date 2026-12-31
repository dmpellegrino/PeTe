import CyclicBH_V08

namespace CyclicBH
open Finset

/-- Extend a nonzero assignment on a chosen support by zero off that support. -/
def layerFill {q n : ℕ} [NeZero q] (A : Finset (Fin n))
    (v : A → {z : ZMod q // z ≠ 0}) (i : Fin n) : ZMod q :=
  if hi : i ∈ A then (v ⟨i, hi⟩).val else 0

lemma support_layerFill {q n : ℕ} [NeZero q] (A : Finset (Fin n))
    (v : A → {z : ZMod q // z ≠ 0}) :
    supp (layerFill A v) = A := by
  ext i
  by_cases hi : i ∈ A
  · simp [supp, layerFill, hi, (v ⟨i, hi⟩).property]
  · simp [supp, layerFill, hi]

/-- An exactly d-active frequency is specified uniquely by its support and
a nonzero frequency value at each coordinate of the support. -/
noncomputable def layerEquiv (q n d : ℕ) [NeZero q] :
    (Σ A : {A : Finset (Fin n) // A.card = d},
        A.val → {z : ZMod q // z ≠ 0}) ≃
      {p : Fin n → ZMod q // (supp p).card = d} := by
  classical
  let F (x : Σ A : {A : Finset (Fin n) // A.card = d},
        A.val → {z : ZMod q // z ≠ 0}) :
      {p : Fin n → ZMod q // (supp p).card = d} :=
    ⟨layerFill x.1.val x.2, by rw [support_layerFill, x.1.property]⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨⟨A,hA⟩,v⟩ ⟨⟨B,hB⟩,w⟩ h
    have he : layerFill A v = layerFill B w := congrArg Subtype.val h
    have hAB : A = B := by
      rw [← support_layerFill A v, he, support_layerFill B w]
    subst B
    have hvw : v = w := by
      funext i
      apply Subtype.ext
      have hi := congrFun he i.val
      simpa [layerFill, i.property] using hi
    subst w
    rfl
  · intro p
    let v : (supp p.val) → {z : ZMod q // z ≠ 0} :=
      fun i => ⟨p.val i.val, (mem_filter.mp i.property).2⟩
    refine ⟨⟨⟨supp p.val,p.property⟩,v⟩, ?_⟩
    apply Subtype.ext
    funext i
    change layerFill (supp p.val) v i = p.val i
    by_cases hi : i ∈ supp p.val
    · simp [layerFill, v, hi]
    · have hz : p.val i = 0 := by simpa [supp] using hi
      simp [layerFill, hi, hz]

/-- Cardinality of exactly d-active frequencies, valid also for d > n and q = 1. -/
theorem cyclicLayerCardinality (q n d : ℕ) [NeZero q] :
    Fintype.card {p : Fin n → ZMod q // (supp p).card = d} =
      n.choose d * (q - 1)^d := by
  classical
  rw [← Fintype.card_congr (layerEquiv q n d), Fintype.card_sigma]
  have hq : Fintype.card {z : ZMod q // z ≠ 0} = q - 1 := by
    rw [Fintype.card_subtype_compl (· = (0 : ZMod q)), Fintype.card_subtype_eq, ZMod.card]
  calc
    _ = ∑ _ : {A : Finset (Fin n) // A.card = d}, (q - 1)^d := by
      apply sum_congr rfl
      intro A _
      rw [Fintype.card_fun, hq, Fintype.card_coe, A.property]
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
      simp

#print axioms CyclicBH.support_layerFill
#print axioms CyclicBH.layerEquiv
#print axioms CyclicBH.cyclicLayerCardinality

end CyclicBH
