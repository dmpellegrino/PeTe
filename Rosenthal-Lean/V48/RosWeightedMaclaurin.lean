import RosWeightedNestedHits
import RosWeightedThresholdDecomp
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

def upperTarget (f : X → ℝ) (t : ℝ) : Finset X := univ.filter fun x => t ≤ f x

def upperDensity (f : X → ℝ) (t : ℝ) : ℝ :=
  ((upperTarget f t).card : ℝ)/Fintype.card X

theorem upperDensity_nonneg (f : X → ℝ) (t : ℝ) : 0 ≤ upperDensity f t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem upperTarget_antitone (f : X → ℝ) : Antitone (upperTarget f) := by
  intro s t h x hx
  exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hx).2⟩

/-- Different thresholds of the same function are nested. -/
theorem nested_threshold_expectation (S : Finset X) (f : X → ℝ) (t : ↥S → ℝ) :
    (∑ σ : Equiv.Perm X, ∏ i : ↥S, if t i ≤ f (σ i.val) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm X) ≤ ∏ i : ↥S, upperDensity f (t i) := by
  classical
  let A : X → Finset X := fun i => if hi : i ∈ S then upperTarget f (t ⟨i,hi⟩) else univ
  have hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [A,dif_pos hi,dif_pos hj]
      rcases le_total (t ⟨i,hi⟩) (t ⟨j,hj⟩) with h | h
      · exact Or.inr (upperTarget_antitone f h)
      · exact Or.inl (upperTarget_antitone f h)
    · exact Or.inl (by simp [A,hj])
    · exact Or.inr (by simp [A,hi])
    · exact Or.inl (by simp [A,hi,hj])
  have he (σ : Equiv.Perm X) : (∀ i : ↥S, t i ≤ f (σ i.val)) ↔ σ ∈ nestedGood S A := by
    rw [mem_nestedGood]
    constructor
    · intro h i hi
      simpa [A,hi,upperTarget] using h ⟨i,hi⟩
    · intro h i
      have hh := h i.val i.property
      simpa [A,i.property,upperTarget] using hh
  simp_rw [prod_boole]
  simp only [mem_univ,true_implies,he]
  rw [sum_boole]
  have h := nested_fraction S A hchain
  have hfilt : (univ.filter fun x : Equiv.Perm X => x ∈ nestedGood S A) = nestedGood S A := by ext x; simp
  rw [hfilt]
  rw [← prod_coe_sort] at h
  simpa [A,upperDensity] using h

theorem mean_threshold_decomp (f : X → ℝ) (T : Finset ℝ) (c : ℝ → ℝ)
    (hr : ∀ x, f x = ∑ t ∈ T, if t ≤ f x then c t else 0) :
    (∑ x, f x)/(Fintype.card X:ℝ) = ∑ t ∈ T, c t*upperDensity f t := by
  classical
  conv_lhs => lhs; arg 2; ext x; rw [hr x]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro t ht
  rw [← sum_filter,sum_const,nsmul_eq_mul,upperDensity,upperTarget]
  ring

/-- Sampling without replacement is dominated by sampling with
replacement for products of a single nonnegative function. This is the
Maclaurin inequality in the V48 proof, derived by nested switching. -/
theorem permutation_maclaurin (S : Finset X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ σ : Equiv.Perm X, ∏ i ∈ S, f (σ i))/(Fintype.card (Equiv.Perm X):ℝ) ≤
      ((∑ x, f x)/(Fintype.card X:ℝ))^S.card := by
  classical
  obtain ⟨T,c,hc,hr⟩ := finite_threshold_decomposition f hf
  let F := Fintype.piFinset (fun _ : ↥S => T)
  have hprod (σ : Equiv.Perm X) :
      (∏ i ∈ S, f (σ i)) =
        ∑ t ∈ F, (∏ i : ↥S, c (t i)) *
          (∏ i : ↥S, if t i ≤ f (σ i.val) then (1:ℝ) else 0) := by
    rw [prod_subtype S (fun _ => Iff.rfl)]
    calc
      _ = ∏ i : ↥S, ∑ t ∈ T, c t*(if t ≤ f (σ i.val) then (1:ℝ) else 0) := by
        apply prod_congr rfl
        intro i hi
        conv_lhs => rw [hr (σ i.val)]
        apply sum_congr rfl
        intro t ht
        by_cases hh : t ≤ f (σ i.val) <;> simp [hh]
      _ = _ := by
        rw [prod_univ_sum]
        apply sum_congr rfl
        intro t ht
        rw [prod_mul_distrib]
  simp_rw [hprod]
  rw [sum_comm,Finset.sum_div]
  simp_rw [← mul_sum,mul_div_assoc]
  have hdom : (∑ t ∈ F, (∏ i : ↥S, c (t i)) *
        ((∑ σ : Equiv.Perm X, ∏ i : ↥S, if t i ≤ f (σ i.val) then (1:ℝ) else 0) /
            Fintype.card (Equiv.Perm X))) ≤
        ∑ t ∈ F, (∏ i : ↥S, c (t i))*(∏ i : ↥S, upperDensity f (t i)) := by
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (nested_threshold_expectation S f t)
      (prod_nonneg fun i _ => hc _)
  refine hdom.trans_eq ?_
  simp_rw [← prod_mul_distrib]
  unfold F
  rw [← prod_univ_sum (fun _ : ↥S => T) (fun _ t => c t * upperDensity f t)]
  simp only [prod_const,card_univ,Fintype.card_coe]
  rw [mean_threshold_decomp f T c hr]

#print axioms permutation_maclaurin
end
end RosWeighted
