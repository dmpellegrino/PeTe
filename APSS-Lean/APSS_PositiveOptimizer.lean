module
public import APSS_PositiveFactor_Stationary
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public section

open scoped BigOperators Topology
open Set Filter
namespace APSS

/-- The positive part of the unit sphere is compact in finite dimension. -/
theorem positive_power_sphere_compact {κ : Type*} [Fintype κ] (a : ℝ) (ha : 0 < a) :
    IsCompact {x : κ → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j^a = 1} := by
  let S : Set (κ → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j^a = 1}
  let K : Set (κ → ℝ) := Icc 0 1
  have hc : Continuous (fun x : κ → ℝ => ∑ j, x j^a) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).rpow_const (by
      intro x; exact Or.inr ha.le)
  have hclosed : IsClosed S := by
    change IsClosed (Ici (0 : κ → ℝ) ∩ (fun x : κ → ℝ => ∑ j, x j^a) ⁻¹' {1})
    exact isClosed_Ici.inter (isClosed_singleton.preimage hc)
  have hk : IsCompact K := isCompact_Icc
  refine hk.of_isClosed_subset hclosed ?_
  intro x hx
  change (∀ j, 0 ≤ x j) ∧ ∑ j, x j^a = 1 at hx
  change 0 ≤ x ∧ x ≤ 1
  refine ⟨hx.1, fun j => ?_⟩
  have H : x j^a ≤ 1 := by
    rw [← hx.2]
    exact Finset.single_le_sum (fun k _ => Real.rpow_nonneg (hx.1 k) _) (Finset.mem_univ j)
  by_contra! h
  have h' := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h ha
  rw [Real.one_rpow] at h'
  linarith

/-- The finite nonnegative power maximization has an actual extremizer. -/
theorem positive_power_sphere_max {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (B : ι → κ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x : κ → ℝ, (∀ j, 0 ≤ x j) ∧ (∑ j, x j^a = 1) ∧
      ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j^a = 1) →
        (∑ i, (∑ j, B i j*w j)^b) ≤ ∑ i, (∑ j, B i j*x j)^b := by
  classical
  let S : Set (κ → ℝ) := {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j^a = 1}
  let F : (κ → ℝ) → ℝ := fun x => ∑ i, (∑ j, B i j*x j)^b
  let j₀ : κ := Classical.choice inferInstance
  have hS : S.Nonempty := by
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_, ?_⟩
    · intro j; by_cases h : j = j₀ <;> simp [h]
    · simp [Real.zero_rpow ha.ne']
  have hc : Continuous F := continuous_finsetSum _ fun i _ =>
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).rpow_const
      (by intro x; exact Or.inr hb.le)
  obtain ⟨x, hx, hm⟩ := (positive_power_sphere_compact (κ := κ) a ha).exists_isMaxOn hS hc.continuousOn
  exact ⟨x, hx.1, hx.2, fun w hw hn => hm ⟨hw, hn⟩⟩

/-- A differentiable real function maximal on the positive half-line has
nonpositive derivative at zero. -/
theorem right_max_derivative_nonpos {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hm : ∀ t : ℝ, 0 ≤ t → f t ≤ f 0) : d ≤ 0 := by
  have hm' : IsMaxOn f (Ici 0) 0 := fun t ht => hm t ht
  have ht : (1:ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)]
    exact fun _ h => h.1
  simpa using hm'.localize.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt ht

/-- A nonzero column cannot be missing from a normalized maximizer: the scalar
increment at a positive entry dominates every error of order h^a. -/
theorem positive_increment_contradiction (a b y β : ℝ) (ha : 1 < a)
    (hb : 0 < b) (hba : b < a) (hy : 0 ≤ y) (hβ : 0 < β)
    (hinc : ∀ h : ℝ, 0 ≤ h → (y+h*β)^b-y^b ≤ h^a) : False := by
  by_cases hz : y = 0
  · let h : ℝ := (β^b/2)^((a-b)⁻¹)
    have hc : 0 < β^b/2 := by positivity
    have hab : 0 < a-b := by linarith
    have hh : 0 < h := Real.rpow_pos_of_pos hc _
    have he : h^(a-b) = β^b/2 := Real.rpow_inv_rpow hc.le hab.ne'
    have ha' : h^a = h^b * (β^b/2) := by
      rw [← he, ← Real.rpow_add hh]
      congr 1
      ring
    have H := hinc h hh.le
    rw [hz, zero_add, Real.zero_rpow hb.ne', sub_zero,
      Real.mul_rpow hh.le hβ.le, ha'] at H
    have H' := (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hh b)).mp H
    linarith [Real.rpow_pos_of_pos hβ b]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hz)
    let F : ℝ → ℝ := fun h => (y+h*β)^b-y^b-h^a
    have hd₁ := (((hasDerivAt_id (0:ℝ)).mul_const β).const_add y).rpow_const
      (p := b) (Or.inl (by simpa using hz))
    have hd₂ : HasDerivAt (fun x : ℝ => x^a) 0 0 := by
      have h := Real.hasDerivAt_rpow_const (x := 0) (p := a) (Or.inr ha.le)
      simpa [Real.zero_rpow (by linarith : a-1 ≠ 0)] using h
    have hd : HasDerivAt F (β*b*y^(b-1)) 0 := by
      have hd₁' : HasDerivAt (fun h : ℝ => (y+h*β)^b-y^b) (β*b*y^(b-1)) 0 := by
        simpa using hd₁.sub_const (y^b)
      have dh := hd₁'.sub hd₂
      change HasDerivAt F (β*b*y^(b-1)-0) 0 at dh
      simpa only [sub_zero] using dh
    have hm : ∀ t : ℝ, 0 ≤ t → F t ≤ F 0 := by
      intro t ht
      simpa [F, Real.zero_rpow (by linarith : a ≠ 0)] using sub_nonpos.mpr (hinc t ht)
    have hd' := right_max_derivative_nonpos hd hm
    have hp : 0 < β*b*y^(b-1) := by positivity
    linarith

/-- Under the normalized global power bound, a nonnegative maximizer
is strictly positive when no column vanishes. -/
theorem normalized_optimizer_positive {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (x : κ → ℝ) (a b : ℝ)
    (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hB : ∀ i j, 0 ≤ B i j) (hcol : ∀ j, ∃ i, 0 < B i j)
    (hx : ∀ j, 0 ≤ x j) (hxn : ∑ j, x j^a = 1)
    (hyn : ∑ i, (∑ j, B i j*x j)^b = 1)
    (hbound : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
      (∑ i, (∑ j, B i j*w j)^b) ≤ (∑ j, w j^a)^(b/a)) :
    ∀ j, 0 < x j := by
  classical
  intro j
  by_contra! hn
  have hz : x j = 0 := le_antisymm hn (hx j)
  obtain ⟨i, hi⟩ := hcol j
  let y : ι → ℝ := fun l => ∑ k, B l k*x k
  have hy (l : ι) : 0 ≤ y l := Finset.sum_nonneg fun k _ => mul_nonneg (hB l k) (hx k)
  apply positive_increment_contradiction a b (y i) (B i j) ha hb hba (hy i) hi
  intro h hh
  let w : κ → ℝ := fun k => x k + if k=j then h else 0
  have hw (k : κ) : 0 ≤ w k := by
    apply add_nonneg (hx k)
    by_cases hk : k=j <;> simp [hk, hh]
  have he (l : ι) : (∑ k, B l k*w k) = y l+h*B l j := by
    calc
      _ = ∑ k, (B l k*x k + if k=j then h*B l j else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k=j
        · subst k; simp [w]; ring
        · simp [w,hk]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [y]
  have hnw : ∑ k, w k^a = 1+h^a := by
    calc
      _ = ∑ k, (x k^a + if k=j then h^a else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k=j
        · subst k; simp [w, hz, Real.zero_rpow (by linarith : a ≠ 0)]
        · simp [w,hk]
      _ = _ := by rw [Finset.sum_add_distrib,hxn]; simp
  have H := hbound w hw
  simp_rw [he] at H
  rw [hnw] at H
  have hmono (l : ι) : y l^b ≤ (y l+h*B l j)^b :=
    Real.rpow_le_rpow (hy l) (le_add_of_nonneg_right (mul_nonneg hh (hB l j))) hb.le
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun l => (y l+h*B l j)^b-y l^b)
    (fun l _ => sub_nonneg.mpr (hmono l)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib] at hsum
  have hy1 : ∑ l, y l^b = 1 := hyn
  rw [hy1] at hsum
  have hr0 : 0 ≤ b/a := by positivity
  have hr1 : b/a ≤ 1 := (div_le_one (by linarith : 0 < a)).2 hba.le
  have hp : 0 ≤ h^a := Real.rpow_nonneg hh _
  have H' := rpow_one_add_le_one_add_mul_self (s := h^a) (by linarith) hr0 hr1
  have H'' : (b/a)*h^a ≤ h^a := mul_le_of_le_one_left hp hr1
  linarith

/-- The bound on the positive unit sphere implies the homogeneous power bound. -/
theorem positive_power_bound_of_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (a b M : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ i j, 0 ≤ B i j)
    (hunit : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j^a = 1) →
      (∑ i, (∑ j, B i j*w j)^b) ≤ M)
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, (∑ j, B i j*w j)^b) ≤ M*(∑ j, w j^a)^(b/a) := by
  let W : ℝ := ∑ j, w j^a
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hw j) _
  by_cases hz : W = 0
  · have he (j : κ) : w j = 0 := by
      have h := Finset.single_le_sum (f := fun j => w j^a)
        (fun k _ => Real.rpow_nonneg (hw k) _) (Finset.mem_univ j)
      change w j^a ≤ W at h
      rw [hz] at h
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hw j) (Ne.symm hne)) a
      linarith
    change _ ≤ M*W^(b/a)
    simp [he, hz, Real.zero_rpow hb.ne', Real.zero_rpow (div_ne_zero hb.ne' ha.ne')]
  · let d : ℝ := W^a⁻¹
    have hd : 0 < d := Real.rpow_pos_of_pos (lt_of_le_of_ne hW (Ne.symm hz)) _
    have hd' : d^a = W := Real.rpow_inv_rpow hW ha.ne'
    let z : κ → ℝ := fun j => w j/d
    have hzn : ∑ j, z j^a = 1 := by
      simp_rw [z, Real.div_rpow (hw _) hd.le, ← Finset.sum_div]
      change W/d^a = 1
      rw [hd', div_self hz]
    have hbound := hunit z (fun j => div_nonneg (hw j) hd.le) hzn
    have he (i : ι) : (∑ j, B i j*w j) = d*(∑ j, B i j*z j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [z]
      field_simp
    have hdb : d^b = W^(b/a) := by
      dsimp [d]
      rw [← Real.rpow_mul hW]
      congr 1
      ring
    calc
      _ = d^b*(∑ i, (∑ j, B i j*z j)^b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [he, Real.mul_rpow hd.le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hB i j) (div_nonneg (hw j) hd.le))]
      _ ≤ d^b*M := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hd.le _)
      _ = _ := by rw [hdb, mul_comm]

/-- The normalized matrix factorization has weights independent of the multiplier.
Strict positivity and stationarity are proved from a nonnegative normalized extremizer. -/
theorem normalized_positive_factor {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (a v b c : ℝ)
    (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hc : 1 ≤ c) (hbc : b ≤ c) (hh : v.HolderTriple a c)
    (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∃ j, 0 < B i j) (hcol : ∀ j, ∃ i, 0 < B i j)
    (x : κ → ℝ) (hx : ∀ j, 0 ≤ x j) (hxn : ∑ j, x j^a = 1)
    (hyn : ∑ i, (∑ j, B i j*x j)^b = 1)
    (hbound : ∀ w : κ → ℝ, (∀ j, 0 ≤ w j) →
      (∑ i, (∑ j, B i j*w j)^b) ≤ (∑ j, w j^a)^(b/a)) :
    ∃ π : ι → κ → ℝ, (∀ i j, 0 ≤ π i j) ∧ (∑ i, ∑ j, π i j = 1) ∧
      ∀ (Z : ι → κ → ℝ) (w : κ → ℝ),
        (∑ i, |∑ j, B i j*Z i j*w j|^b) ≤
        (∑ i, ∑ j, π i j*|Z i j|^v)^(b/v)*(∑ j, |w j|^a)^(b/a) := by
  have hx' := normalized_optimizer_positive B x a b ha hb hba hB hcol hx hxn hyn hbound
  let y : ι → ℝ := fun i => ∑ j, B i j*x j
  have hy (i : ι) : 0 < y i := by
    obtain ⟨j,hj⟩ := hrow i
    exact (mul_pos hj (hx' j)).trans_le (Finset.single_le_sum
      (fun k _ => mul_nonneg (hB i k) (hx k)) (Finset.mem_univ j))
  have hs := positive_stationarity B x y a b (by linarith) hb hx' hy hxn hyn (fun _ => rfl) hbound
  obtain ⟨hπ, hm, _⟩ := positive_marginals B x y a b hB hx' hy (fun _ => rfl) hs
  refine ⟨fun i j => B i j*x j*y i^(b-1), hπ, ?_, ?_⟩
  · simp_rw [hm]
    exact hyn
  · intro Z w
    exact positive_matrix_power B Z x w y a v b c hb hc hbc hh hB hx' hy
      (fun _ => rfl) hyn hs

/-- Finite positive factorization for matrices without zero rows or columns,
with M the exact maximum of the output b-power on the positive a-unit sphere. -/
theorem positive_factor_no_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (B : ι → κ → ℝ) (a v b c : ℝ)
    (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hc : 1 ≤ c) (hbc : b ≤ c) (hh : v.HolderTriple a c)
    (hB : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∃ j, 0 < B i j) (hcol : ∀ j, ∃ i, 0 < B i j) :
    ∃ M : ℝ, 0 < M ∧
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
  obtain ⟨x,hx,hxn,hmax⟩ := positive_power_sphere_max B a b ha0 hb
  let M : ℝ := ∑ i, (∑ j, B i j*x j)^b
  have hxp : ∃ j, 0 < x j := by
    by_contra! h
    have hz (j : κ) : x j = 0 := le_antisymm (h j) (hx j)
    simp [hz, Real.zero_rpow ha0.ne'] at hxn
  obtain ⟨j,hj⟩ := hxp
  obtain ⟨i,hi⟩ := hcol j
  have hji : 0 < ∑ k, B i k*x k :=
    (mul_pos hi hj).trans_le (Finset.single_le_sum
      (fun k _ => mul_nonneg (hB i k) (hx k)) (Finset.mem_univ j))
  have hM : 0 < M :=
    (Real.rpow_pos_of_pos hji b).trans_le (Finset.single_le_sum
      (fun l _ => Real.rpow_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hB l k) (hx k)) _) (Finset.mem_univ i))
  have hbound := positive_power_bound_of_unit B a b M ha0 hb hB hmax
  let d : ℝ := M^b⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos hM _
  have hdb : d^b = M := Real.rpow_inv_rpow hM.le hb.ne'
  let C : ι → κ → ℝ := fun i j => B i j/d
  have hC : ∀ i j, 0 ≤ C i j := fun i j => div_nonneg (hB i j) hd.le
  have hCr (i : ι) : ∃ j, 0 < C i j := by
    obtain ⟨j,hj⟩ := hrow i
    exact ⟨j,div_pos hj hd⟩
  have hCc (j : κ) : ∃ i, 0 < C i j := by
    obtain ⟨i,hi⟩ := hcol j
    exact ⟨i,div_pos hi hd⟩
  have he (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) :
      (∑ i, (∑ j, C i j*w j)^b) = (∑ i, (∑ j, B i j*w j)^b)/M := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have h' : (∑ j, C i j*w j) = (∑ j, B i j*w j)/d := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [C]
      ring
    rw [h', Real.div_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hB i j) (hw j)) hd.le, hdb]
  have hCnorm : ∑ i, (∑ j, C i j*x j)^b = 1 := by
    rw [he x hx]
    exact div_self hM.ne'
  have hCb (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j) :
      (∑ i, (∑ j, C i j*w j)^b) ≤ (∑ j, w j^a)^(b/a) := by
    rw [he w hw, div_le_iff₀ hM, mul_comm]
    exact hbound w hw
  obtain ⟨π,hπ,hπn,hπb⟩ := normalized_positive_factor C a v b c ha hb hba hc hbc hh
    hC hCr hCc x hx hxn hCnorm hCb
  refine ⟨M,hM,⟨x,hx,hxn,rfl⟩,hbound,π,hπ,hπn,?_⟩
  intro Z w
  have h' (i : ι) : (∑ j, B i j*Z i j*w j) = d*(∑ j, C i j*Z i j*w j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [C]
    field_simp
  simp_rw [h', abs_mul, abs_of_pos hd, Real.mul_rpow hd.le (abs_nonneg _), ← Finset.mul_sum, hdb]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hπb Z w) hM.le

#print axioms positive_power_sphere_compact
#print axioms positive_power_sphere_max
#print axioms right_max_derivative_nonpos
#print axioms positive_increment_contradiction
#print axioms normalized_optimizer_positive
#print axioms positive_power_bound_of_unit
#print axioms normalized_positive_factor
#print axioms positive_factor_no_zero
end APSS
