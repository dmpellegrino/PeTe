/- Finite label averaging in the block reduction (Lemma 2.1). -/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.Seminorm
import Mathlib.Tactic
open scoped BigOperators
open Classical
namespace QuditBlockReduction
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def retained {r : ℕ} (S : Finset V) (c : V → Fin r) : Prop :=
  Function.Injective (fun v : ↥S => c v)

def goodEquiv {r : ℕ} (S : Finset V) (hS : S.card = r) :
    {c : V → Fin r // retained S c} ≃ ((↥S ≃ Fin r) × ({v : V // v ∉ S} → Fin r)) where
  toFun c := (Equiv.ofBijective (fun v : ↥S => c.val v)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨c.property, by simpa using hS⟩),
    fun v => c.val v)
  invFun x := ⟨fun v => if h : v ∈ S then x.1 ⟨v,h⟩ else x.2 ⟨v,h⟩, by
    intro a b he
    change (if h : (a:V) ∈ S then x.1 ⟨a,h⟩ else x.2 ⟨a,h⟩) =
      (if h : (b:V) ∈ S then x.1 ⟨b,h⟩ else x.2 ⟨b,h⟩) at he
    simpa only [dif_pos a.property, dif_pos b.property, Equiv.apply_eq_iff_eq] using he⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    by_cases h : v ∈ S <;> simp [h]
  right_inv x := by
    apply Prod.ext
    · ext v
      simp [v.property]
    · funext v
      simp [v.property]

theorem count_retained {r : ℕ} (S : Finset V) (hS : S.card = r) :
    (Finset.univ.filter (fun c : V → Fin r => retained S c)).card =
      r.factorial * r^(Fintype.card V-r) := by
  have hc : Fintype.card {c : V → Fin r // retained S c} =
      (Finset.univ.filter (fun c : V → Fin r => retained S c)).card :=
    Fintype.card_of_subtype _ (fun c => by simp)
  rw [← hc]
  rw [Fintype.card_congr (goodEquiv S hS), Fintype.card_prod]
  have e : ↥S ≃ Fin r := (Fintype.equivFin ↥S).trans (finCongr (by simpa using hS))
  rw [Fintype.card_equiv e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl]
  simp [hS]

theorem fraction_retained {r : ℕ} (hr : 0 < r) (S : Finset V) (hS : S.card = r) :
    ((Finset.univ.filter (fun c : V → Fin r => retained S c)).card : ℝ) /
      (Fintype.card (V → Fin r) : ℝ) = (r.factorial : ℝ)/(r : ℝ)^r := by
  rw [count_retained S hS, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have hn : r ≤ Fintype.card V := hS ▸ Finset.card_le_univ S
  have hh : (r : ℝ) ≠ 0 := by positivity
  rw [← Nat.sub_add_cancel hn, pow_add]
  -- The preceding rewrite affects every occurrence of card V; normalize the subtraction.
  simp only [Nat.add_sub_cancel_right]
  field_simp
  <;> ring

theorem factorial_bound (r : ℕ) :
    (r : ℝ)^r / r.factorial ≤ (Real.exp 1)^r := by
  simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (x := (r:ℝ))
    (Nat.cast_nonneg r) r

section Norm
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable {r : ℕ}

def cut (S : I → Finset V) (A : I → E) (c : V → Fin r) (L : Finset (Fin r)) : E :=
  ∑ i, if ∀ l ∈ L, ∃ v ∈ S i, c v = l then A i else 0

def select (S : I → Finset V) (A : I → E) (c : V → Fin r) : E :=
  ∑ i, if retained (S i) c then A i else 0

theorem retained_iff (S : Finset V) (hS : S.card = r) (c : V → Fin r) :
    retained S c ↔ ∀ l : Fin r, ∃ v ∈ S, c v = l := by
  let e : ↥S ≃ Fin r := (Fintype.equivFin ↥S).trans (finCongr (by simpa using hS))
  change Function.Injective (fun v : ↥S => c v) ↔ _
  constructor
  · intro h l
    have hb := (Fintype.bijective_iff_injective_and_card (fun v : ↥S => c v)).2 ⟨h,Fintype.card_congr e⟩
    obtain ⟨v,hv⟩ := hb.2 l
    exact ⟨v,v.property,hv⟩
  · intro h
    have hs : Function.Surjective (fun v : ↥S => c v) := by
      intro l
      obtain ⟨v,hv,he⟩ := h l
      exact ⟨⟨v,hv⟩,he⟩
    exact ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs,Fintype.card_congr e⟩).1

theorem cut_empty (S : I → Finset V) (A : I → E) (c : V → Fin r) :
    cut S A c ∅ = ∑ i,A i := by simp [cut]

theorem cut_univ (S : I → Finset V) (A : I → E) (hS : ∀ i, (S i).card = r)
    (c : V → Fin r) : cut S A c Finset.univ = select S A c := by
  simp [cut, select, retained_iff _ (hS _)]

/-- Each cut is obtained by applying identity minus the partial-trace map
on the omitted block. This is an abstract norm-space reduction with
the partial-trace action and contractivity as explicit hypotheses. -/
theorem norm_cut (S : I → Finset V) (A : I → E) (c : V → Fin r)
    (T : Fin r → E →L[ℝ] E)
    (hT : ∀ l, ‖T l‖ ≤ 1)
    (hact : ∀ l i, T l (A i) = if ∃ v ∈ S i, c v = l then 0 else A i)
    (L : Finset (Fin r)) :
    ‖cut S A c L‖ ≤ (2 : ℝ)^L.card * ‖∑ i,A i‖ := by
  induction L using Finset.induction_on with
  | empty => simp [cut_empty]
  | @insert l L hl ih =>
    have he : cut S A c (insert l L) = cut S A c L - T l (cut S A c L) := by
      unfold cut
      rw [map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.forall_mem_insert]
      by_cases h1 : ∃ v ∈ S i, c v = l <;>
        by_cases h2 : ∀ j ∈ L, ∃ v ∈ S i, c v = j
      · simp [h1, if_pos h2, hact]
      · simp [h1, if_neg h2, hact]
      · simp [h1, if_pos h2, hact]
      · simp [h1, if_neg h2, hact]
    rw [he, Finset.card_insert_of_not_mem hl, pow_succ]
    have hh : ‖T l (cut S A c L)‖ ≤ ‖cut S A c L‖ := calc
      _ ≤ ‖T l‖ * ‖cut S A c L‖ := (T l).le_opNorm _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hT l) (norm_nonneg _)
    calc
      _ ≤ ‖cut S A c L‖ + ‖T l (cut S A c L)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖cut S A c L‖ := by linarith
      _ ≤ 2 * ((2:ℝ)^L.card * ‖∑ i,A i‖) := by gcongr
      _ = _ := by ring

theorem sum_select (S : I → Finset V) (A : I → E) (hS : ∀ i, (S i).card = r) :
    (∑ c : V → Fin r, select S A c) =
      ((r.factorial * r^(Fintype.card V-r) : ℕ) : ℝ) • (∑ i,A i) := by
  unfold select
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, ← count_retained (S i) (hS i)]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

theorem reduction (hr : 0 < r) (S : I → Finset V) (A : I → E)
    (hS : ∀ i, (S i).card = r) (N : Seminorm ℝ E) (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ c : V → Fin r, N (select S A c) ≤ M * ‖select S A c‖)
    (T : (V → Fin r) → Fin r → E →L[ℝ] E)
    (hT : ∀ c l, ‖T c l‖ ≤ 1)
    (hact : ∀ c l i, T c l (A i) = if ∃ v ∈ S i, c v = l then 0 else A i) :
    N (∑ i,A i) ≤ (2 * Real.exp 1)^r * M * ‖∑ i,A i‖ := by
  let C : ℝ := ((r.factorial * r^(Fintype.card V-r) : ℕ):ℝ)
  have hC : 0 < C := by dsimp [C]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (pow_pos hr _)
  have hn : ∀ c : V → Fin r, ‖select S A c‖ ≤ (2:ℝ)^r * ‖∑ i,A i‖ := by
    intro c
    have h := norm_cut S A c (T c) (hT c) (hact c) Finset.univ
    rwa [cut_univ S A hS, Finset.card_univ, Fintype.card_fin] at h
  have hs : C * N (∑ i,A i) ≤ (Fintype.card (V → Fin r) : ℝ) *
      (M * ((2:ℝ)^r * ‖∑ i,A i‖)) := by
    calc
      _ = N (C • (∑ i,A i)) := by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hC]
      _ = N (∑ c : V → Fin r, select S A c) := by rw [sum_select S A hS]
      _ ≤ ∑ c : V → Fin r, N (select S A c) := by
        generalize (Finset.univ : Finset (V → Fin r)) = U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert c U hc ih =>
          rw [Finset.sum_insert hc, Finset.sum_insert hc]
          exact (map_add_le_add N _ _).trans (add_le_add_left ih _)
      _ ≤ ∑ _c : V → Fin r, M * ((2:ℝ)^r * ‖∑ i,A i‖) :=
        Finset.sum_le_sum (fun c _ => (hlocal c).trans (mul_le_mul_of_nonneg_left (hn c) hM))
      _ = _ := by simp
  by_cases hi : Nonempty I
  · let i : I := Classical.choice hi
    have hfrac := fraction_retained hr (S i) (hS i)
    rw [count_retained (S i) (hS i)] at hfrac
    change C / (Fintype.card (V → Fin r) : ℝ) = (r.factorial : ℝ) / (r : ℝ)^r at hfrac
    have hf : (Fintype.card (V → Fin r) : ℝ) / C = (r : ℝ)^r / r.factorial := by
      have hh := congrArg Inv.inv hfrac
      simpa only [inv_div] using hh
    calc
      _ ≤ (Fintype.card (V → Fin r) : ℝ)/C * (M * ((2:ℝ)^r * ‖∑ i,A i‖)) := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hC).2 (by simpa only [mul_comm (N (∑ i,A i)) C] using hs)
      _ ≤ (Real.exp 1)^r * (M * ((2:ℝ)^r * ‖∑ i,A i‖)) := by
        rw [hf]
        exact mul_le_mul_of_nonneg_right (factorial_bound r) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · haveI : IsEmpty I := not_nonempty_iff.mp hi
    simp

end Norm
#print axioms count_retained
#print axioms fraction_retained
#print axioms factorial_bound
#print axioms norm_cut
#print axioms reduction
end
end QuditBlockReduction
