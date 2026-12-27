import RosExist
import RosBinom
import RosSparse
open Finset RosExist RosSparse
namespace RosBridge

theorem exceptional_bound (m b M a r h : ℕ) (hm : 0 < m) (hb : 0 < b) (hr : 0 < r) :
    bound (m*b) M b a r h ≤
    ((m*b).choose a : ℝ) * ((M.choose h : ℝ) * (Real.exp 1 * a / (m*r))^(r*h)) := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (RosBinom.choose_le b r hb hr) h) (by positivity)).trans ?_
  rw [← pow_mul, ← mul_pow, Nat.cast_mul]
  have he : Real.exp 1 * b / r * ((a:ℝ) / (m*b)) = Real.exp 1 * a / (m*r) := by
    field_simp
    ring
  rw [he]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
def blocks (π : I → Equiv.Perm (J × K)) (l : I × J) : Finset (J × K) :=
  univ.image fun k => π l.1 (l.2,k)

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
lemma block_inj (π : I → Equiv.Perm (J × K)) (l : I × J) :
    Function.Injective (fun k => π l.1 (l.2,k)) := by
  intro x y e
  exact (Prod.mk.inj ((π l.1).injective e)).2

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem size (π : I → Equiv.Perm (J × K)) (l : I × J) :
    (blocks π l).card = Fintype.card K := by
  rw [blocks, card_image_of_injective _ (block_inj π l), card_univ]

omit [Fintype I] [Fintype J] [DecidableEq I] in
lemma hits (π : I → Equiv.Perm (J × K)) (l : I × J) (A : Finset (J × K)) :
    (blocks π l ∩ A).card = (univ.filter fun k => π l.1 (l.2,k) ∈ A).card := by
  rw [← card_image_of_injective _ (block_inj π l)]
  congr 1
  ext x
  simp only [blocks,mem_inter,mem_image,mem_univ,true_and,mem_filter]
  constructor
  · rintro ⟨⟨k,rfl⟩,hk⟩
    exact ⟨k,hk,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,rfl⟩,hk⟩

theorem select [Nonempty J] [Nonempty K] (R : Finset ℕ) (hr : ∀ r ∈ R, 0 < r)
    (h : ℕ → ℕ → ℕ) (C : ℕ → ℝ) (hc : ∀ r ∈ R, 0 ≤ C r)
    (δ : ℝ) (hδ : ((Fintype.card J : ℝ) * R.card) * δ < 1)
    (hh : ∀ a ∈ Icc 1 (Fintype.card J), ∀ r ∈ R, (h a r : ℝ) ≤ C r * a + 1)
    (hb : ∀ a ∈ Icc 1 (Fintype.card J), ∀ r ∈ R,
      bound (Fintype.card (J × K)) (Fintype.card (I × J)) (Fintype.card K) a r (h a r) ≤ δ) :
    ∃ π : I → Equiv.Perm (J × K), ∀ r ∈ R, ∀ q : ℝ, 0 < q →
      ∀ z : J × K → ℝ, (∀ i, 0 ≤ z i) →
      (univ.filter fun i => 0 < z i).card ≤ Fintype.card J →
      ∑ l, ranked (blocks π l) z r ^ q ≤ C r * ∑ i, z i ^ q := by
  let P := Icc 1 (Fintype.card J) ×ˢ R
  have hP : (P.card : ℝ) * δ < 1 := by
    simpa [P,card_product,Nat.card_Icc] using hδ
  obtain ⟨π,hπ⟩ := partitions (I:=I) (J:=J) (K:=K) P h δ hP
    (fun t ht => hb _ (mem_product.mp ht).1 _ (mem_product.mp ht).2)
  refine ⟨π, ?_⟩
  intro r hR q hq z hz hs
  apply order_statistic_bound _ _ (hr r hR) hq (hc r hR) hz hs
  intro A ha hA
  have ha' := mem_Icc.mpr (And.intro ha hA)
  have hn := hπ A r (mem_product.mpr ⟨ha',hR⟩)
  have ht : ((rich π A r).card : ℝ) + 1 ≤ (h A.card r : ℝ) := by exact_mod_cast hn
  simp only [hits]
  exact le_of_add_le_add_right (ht.trans (hh _ ha' r hR))
#print axioms select
end RosBridge
