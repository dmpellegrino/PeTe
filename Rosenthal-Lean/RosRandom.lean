import RosLow
import RosUnion
open Real Finset RosKh
namespace RosRandom

lemma concentration {Ω : Type} [Fintype Ω] [Nonempty Ω] (N : ℕ)
    (f : Ω → ℝ) (t : ℝ) (hf : ∑ u, exp (f u) ≤ Fintype.card Ω * exp (-t)) :
    RosUnion.mass (univ.filter fun σ : Fin N → Ω => 0 < ∑ j, f (σ j)) ≤ exp (-(N*t)) := by
  classical
  let W := fun σ : Fin N → Ω => ∏ j, exp (f (σ j))
  let B := univ.filter fun σ : Fin N → Ω => 0 < ∑ j, f (σ j)
  have h : (B.card : ℝ) ≤ ∑ σ, W σ := by
    calc
      _ = ∑ _σ ∈ B, (1:ℝ) := by simp
      _ ≤ ∑ σ ∈ B, W σ := by
        apply sum_le_sum
        intro σ hσ
        unfold W
        rw [← Real.exp_sum]
        exact Real.one_le_exp_iff.mpr (mem_filter.mp hσ).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ =>
        prod_nonneg fun _ _ => (exp_pos _).le
  rw [RosUnion.mass, div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card (Fin N → Ω))]
  refine h.trans ?_
  unfold W
  rw [← Fintype.prod_sum (fun (_ : Fin N) (u : Ω) => exp (f u)),prod_const,
    card_univ,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    ← mul_neg,exp_nat_mul,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) hf _

lemma simultaneous {Ω X : Type} [Fintype Ω] [Nonempty Ω] (N : ℕ) (s : Finset X)
    (f : X → Bool → Ω → ℝ) (t : ℝ)
    (hf : ∀ x ∈ s, ∀ i, ∑ u, exp (f x i u) ≤ Fintype.card Ω * exp (-t))
    (budget : (s.card:ℝ) * 2 * exp (-(N*t)) < 1) :
    ∃ σ : Fin N → Ω, ∀ x ∈ s, ∀ i, ∑ j, f x i (σ j) ≤ 0 := by
  classical
  let B := fun z : X × Bool => univ.filter fun σ : Fin N → Ω => 0 < ∑ j, f z.1 z.2 (σ j)
  let P := s ×ˢ (univ : Finset Bool)
  have h := RosUnion.union_bound P B (exp (-(N*t)))
    (fun z hz => concentration N _ t (hf _ (mem_product.mp hz).1 z.2))
  have hu : RosUnion.mass (P.biUnion B) < 1 := h.trans_lt (by simpa [P] using budget)
  by_contra! hbad
  have he : P.biUnion B = univ := by
    apply eq_univ_of_forall
    intro σ
    obtain ⟨x,hx,i,hi⟩ := hbad σ
    exact mem_biUnion.mpr ⟨(x,i),mem_product.mpr ⟨hx,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  rw [he,RosUnion.mass,card_univ,div_self (by positivity)] at hu
  exact lt_irrefl _ hu
end RosRandom
