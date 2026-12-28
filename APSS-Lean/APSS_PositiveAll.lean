module
public import APSS_PositiveOptimizer
public section
open scoped BigOperators
namespace APSS

/-- A finite sum can be restricted to a subtype containing its support. -/
theorem sum_subtype_support {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hf : ∀ a, ¬p a → f a = 0) :
    (∑ a : {a // p a}, f a) = ∑ a, f a := by
  classical
  rw [← Finset.subtype_univ p, Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a _ ha
  exact hf a (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

/-- The sum of a nonnegative family on a subtype is bounded by the full sum. -/
theorem sum_subtype_nonneg_le {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a : {a // p a}, f a) ≤ ∑ a, f a := by
  classical
  rw [← Finset.subtype_univ p, Finset.sum_subtype_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hf a)

/-- Delete zero rows and columns before summing any scalar function of the row sums. -/
theorem sum_matrix_support {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]
    (F : ι → κ → ℝ) (φ : ℝ → ℝ) (hφ : φ 0 = 0)
    (hr : ∀ i, ¬p i → ∀ j, F i j = 0)
    (hc : ∀ j, ¬q j → ∀ i, F i j = 0) :
    (∑ i : {i // p i}, φ (∑ j : {j // q j}, F i j)) = ∑ i, φ (∑ j, F i j) := by
  classical
  calc
    _ = ∑ i : {i // p i}, φ (∑ j, F i j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_subtype_support q (F i) (fun j h => hc j h i)]
    _ = _ := sum_subtype_support p (fun i => φ (∑ j, F i j)) (fun i hi => by simp [hr i hi,hφ])

/-- The deterministic finite-exponent factorization, without a nonzero-row or
nonzero-column hypothesis. M is the attained positive-sphere optimum. -/
theorem positive_factor_all {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    (B : ι → κ → ℝ) (a v b c : ℝ)
    (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hc : 1 ≤ c) (hbc : b ≤ c) (hh : v.HolderTriple a c)
    (hB : ∀ i j, 0 ≤ B i j) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j^a = 1) ∧
        (∑ i, (∑ j, B i j*x j)^b) = M) ∧
      (∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
        (∑ i, (∑ j, B i j*w j)^b) ≤ M*(∑ j, w j^a)^(b/a)) ∧
      ∃ π : ι → κ → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j = 1) ∧
        ∀ (Z : ι → κ → ℝ) (w : κ → ℝ),
          (∑ i, |∑ j, B i j*Z i j*w j|^b) ≤
          M*(∑ i, ∑ j, π i j*|Z i j|^v)^(b/v)*(∑ j, |w j|^a)^(b/a) := by
  classical
  have ha0 : 0 < a := by linarith
  by_cases hz : ∀ i j, B i j = 0
  · let i₀ : ι := Classical.choice inferInstance
    let j₀ : κ := Classical.choice inferInstance
    refine ⟨0,le_rfl,⟨fun j => if j=j₀ then 1 else 0,?_,?_,?_⟩,?_,
      fun i j => if i=i₀ then (if j=j₀ then 1 else 0) else 0,?_,?_,?_⟩
    · intro j
      by_cases h : j=j₀ <;> simp [h]
    · simp [Real.zero_rpow ha0.ne']
    · simp [hz,Real.zero_rpow hb.ne']
    · intro w hw
      simp [hz,Real.zero_rpow hb.ne']
    · intro i j
      by_cases hi : i=i₀ <;> by_cases hj : j=j₀ <;> simp [hi,hj]
    · simp
    · intro Z w
      simp [hz,Real.zero_rpow hb.ne']
  · let p : ι → Prop := fun i => ∃ j, 0 < B i j
    let q : κ → Prop := fun j => ∃ i, 0 < B i j
    let I := {i // p i}
    let J := {j // q j}
    have hzr (i : ι) (hi : ¬p i) (j : κ) : B i j = 0 := by
      apply le_antisymm _ (hB i j)
      exact le_of_not_gt (fun h => hi ⟨j,h⟩)
    have hzc (j : κ) (hj : ¬q j) (i : ι) : B i j = 0 := by
      apply le_antisymm _ (hB i j)
      exact le_of_not_gt (fun h => hj ⟨i,h⟩)
    push Not at hz
    obtain ⟨i₁,j₁,h₁⟩ := hz
    have h₁' : 0 < B i₁ j₁ := lt_of_le_of_ne (hB i₁ j₁) (Ne.symm h₁)
    haveI : Nonempty J := ⟨⟨j₁,⟨i₁,h₁'⟩⟩⟩
    let C : I → J → ℝ := fun i j => B i j
    have hCr (i : I) : ∃ j : J, 0 < C i j := by
      obtain ⟨j,hj⟩ := i.property
      exact ⟨⟨j,⟨i,hj⟩⟩,hj⟩
    have hCc (j : J) : ∃ i : I, 0 < C i j := by
      obtain ⟨i,hi⟩ := j.property
      exact ⟨⟨i,⟨j,hi⟩⟩,hi⟩
    obtain ⟨M,hM,⟨x,hx,hxn,hxo⟩,hnorm,π,hπ,hπn,hπb⟩ :=
      positive_factor_no_zero C a v b c ha hb hba hc hbc hh
        (fun i j => hB i j) hCr hCc
    let x' : κ → ℝ := fun j => if hj : q j then x ⟨j,hj⟩ else 0
    let π' : ι → κ → ℝ := fun i j =>
      if hi : p i then (if hj : q j then π ⟨i,hi⟩ ⟨j,hj⟩ else 0) else 0
    have hx'e (j : J) : x' j = x j := by simp [x',j.property]
    have hx'z (j : κ) (hj : ¬q j) : x' j = 0 := by simp [x',hj]
    have hπ'e (i : I) (j : J) : π' i j = π i j := by simp [π',i.property,j.property]
    have hπ'r (i : ι) (hi : ¬p i) (j : κ) : π' i j = 0 := by simp [π',hi]
    have hπ'c (j : κ) (hj : ¬q j) (i : ι) : π' i j = 0 := by simp [π',hj]
    have hpow (w : κ → ℝ) :
        (∑ i : I, (∑ j : J, C i j*w j)^b) = ∑ i, (∑ j, B i j*w j)^b :=
      sum_matrix_support p q (fun i j => B i j*w j) (fun u => u^b)
        (Real.zero_rpow hb.ne') (fun i hi j => by simp [hzr i hi j])
        (fun j hj i => by simp [hzc j hj i])
    have hπpow (Z : ι → κ → ℝ) :
        (∑ i : I, ∑ j : J, π i j*|Z i j|^v) = ∑ i, ∑ j, π' i j*|Z i j|^v := by
      have He := sum_matrix_support p q (fun i j => π' i j*|Z i j|^v) (fun u => u)
        rfl (fun i hi j => by simp [hπ'r i hi j]) (fun j hj i => by simp [hπ'c j hj i])
      simpa only [hπ'e] using He
    refine ⟨M,hM.le,⟨x',?_,?_,?_⟩,?_,π',?_,?_,?_⟩
    · intro j
      by_cases hj : q j
      · exact (by simpa [x',hj] using hx ⟨j,hj⟩)
      · simp [x',hj]
    · have He := sum_subtype_support q (fun j => (x' j)^a)
        (fun j hj => by simp [hx'z j hj,Real.zero_rpow ha0.ne'])
      rw [← He]
      simpa only [hx'e] using hxn
    · rw [← hpow x']
      simpa only [hx'e] using hxo
    · intro w hw
      rw [← hpow w]
      apply (hnorm (fun j => w j) (fun j => hw j)).trans
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hw j) _)
        (sum_subtype_nonneg_le q (fun j => w j^a) (fun j => Real.rpow_nonneg (hw j) _))
        (div_nonneg hb.le ha0.le)
    · intro i j
      by_cases hi : p i
      · by_cases hj : q j
        · simpa [π',hi,hj] using hπ ⟨i,hi⟩ ⟨j,hj⟩
        · simp [π',hj]
      · simp [π',hi]
    · have H := hπpow (fun _ _ => 1)
      simp only [abs_one,Real.one_rpow,mul_one] at H
      exact H.symm.trans hπn
    · intro Z w
      have He := sum_matrix_support p q (fun i j => B i j*Z i j*w j) (fun u => |u|^b)
        (by simp [Real.zero_rpow hb.ne']) (fun i hi j => by simp [hzr i hi j])
        (fun j hj i => by simp [hzc j hj i])
      rw [← He]
      refine (hπb (fun i j => Z i j) (fun j => w j)).trans ?_
      rw [hπpow Z]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM.le (Real.rpow_nonneg
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (by
            by_cases hi : p i <;> by_cases hj : q j <;>
              simp [π',hi,hj,hπ]) (Real.rpow_nonneg (abs_nonneg _) _)) _))
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
        (sum_subtype_nonneg_le q (fun j => |w j|^a) (fun j => Real.rpow_nonneg (abs_nonneg _) _))
        (div_nonneg hb.le ha0.le)

#print axioms sum_subtype_support
#print axioms sum_subtype_nonneg_le
#print axioms sum_matrix_support
#print axioms positive_factor_all
end APSS
