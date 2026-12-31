import RosWeightedMaclaurin

open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- Joint upper-threshold probabilities for different functions which are
all monotone in a common scalar ordering. -/
theorem revised29_nested_monotone_threshold (S : Finset X) (b : X → ℝ)
    (g : X → X → ℝ) (hg : ∀ i x y, b x ≤ b y → g i x ≤ g i y)
    (t : ↥S → ℝ) :
    (∑ σ : Equiv.Perm X, ∏ i : ↥S, if t i ≤ g i.val (σ i.val) then (1:ℝ) else 0) /
      Fintype.card (Equiv.Perm X) ≤
      ∏ i : ↥S, upperDensity (g i.val) (t i) := by
  classical
  let A : X → Finset X := fun i => if hi : i ∈ S then upperTarget (g i) (t ⟨i,hi⟩) else univ
  have hchain : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i := by
    intro i j
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [A,dif_pos hi,dif_pos hj]
      by_cases h : upperTarget (g i) (t ⟨i,hi⟩) ⊆ upperTarget (g j) (t ⟨j,hj⟩)
      · exact Or.inl h
      · right
        intro y hy
        by_contra hyn
        apply h
        intro x hx
        by_contra hxnot
        have hxi : t ⟨i,hi⟩ ≤ g i x := (mem_filter.mp hx).2
        have hyj : t ⟨j,hj⟩ ≤ g j y := (mem_filter.mp hy).2
        rcases le_total (b x) (b y) with hle | hle
        · exact hyn (mem_filter.mpr ⟨mem_univ _,hxi.trans (hg i x y hle)⟩)
        · exact hxnot (mem_filter.mpr ⟨mem_univ _,hyj.trans (hg j y x hle)⟩)
    · exact Or.inl (by simp [A,hj])
    · exact Or.inr (by simp [A,hi])
    · exact Or.inl (by simp [A,hi,hj])
  have he (σ : Equiv.Perm X) :
      (∀ i : ↥S, t i ≤ g i.val (σ i.val)) ↔ σ ∈ nestedGood S A := by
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

/-- A finite negative-dependence estimate, generalizing the common-function
Maclaurin bound. It is the joint moment input needed for positive permutation
sums appearing in the symmetric-basis classification. -/
theorem revised29_permutation_monotone_product (S : Finset X) (b : X → ℝ)
    (g : X → X → ℝ) (hg0 : ∀ i x, 0 ≤ g i x)
    (hg : ∀ i x y, b x ≤ b y → g i x ≤ g i y) :
    (∑ σ : Equiv.Perm X, ∏ i ∈ S, g i (σ i)) /
      (Fintype.card (Equiv.Perm X):ℝ) ≤
      ∏ i ∈ S, (∑ x, g i x)/(Fintype.card X:ℝ) := by
  classical
  choose T c hc hr using fun i : ↥S => finite_threshold_decomposition (g i.val) (hg0 i.val)
  let F := Fintype.piFinset T
  have hprod (σ : Equiv.Perm X) :
      (∏ i ∈ S, g i (σ i)) =
        ∑ t ∈ F, (∏ i : ↥S, c i (t i)) *
          (∏ i : ↥S, if t i ≤ g i.val (σ i.val) then (1:ℝ) else 0) := by
    rw [prod_subtype S (fun _ => Iff.rfl)]
    calc
      _ = ∏ i : ↥S, ∑ t ∈ T i, c i t*(if t ≤ g i.val (σ i.val) then (1:ℝ) else 0) := by
        apply prod_congr rfl
        intro i hi
        conv_lhs => rw [hr i (σ i.val)]
        apply sum_congr rfl
        intro t ht
        by_cases hh : t ≤ g i.val (σ i.val) <;> simp [hh]
      _ = _ := by
        rw [prod_univ_sum]
        apply sum_congr rfl
        intro t ht
        rw [prod_mul_distrib]
  simp_rw [hprod]
  rw [sum_comm,Finset.sum_div]
  simp_rw [← mul_sum,mul_div_assoc]
  have hdom : (∑ t ∈ F, (∏ i : ↥S, c i (t i)) *
        ((∑ σ : Equiv.Perm X, ∏ i : ↥S, if t i ≤ g i.val (σ i.val) then (1:ℝ) else 0) /
            Fintype.card (Equiv.Perm X))) ≤
        ∑ t ∈ F, (∏ i : ↥S, c i (t i))*(∏ i : ↥S, upperDensity (g i.val) (t i)) := by
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (revised29_nested_monotone_threshold S b g hg t)
      (prod_nonneg fun i _ => hc i _)
  refine hdom.trans_eq ?_
  simp_rw [← prod_mul_distrib]
  unfold F
  rw [← prod_univ_sum T (fun i t => c i t * upperDensity (g i.val) t)]
  simp_rw [← mean_threshold_decomp _ _ _ (hr _)]
  rw [prod_subtype S (fun _ => Iff.rfl)]

#print axioms revised29_nested_monotone_threshold
#print axioms revised29_permutation_monotone_product

end
end RosWeighted
