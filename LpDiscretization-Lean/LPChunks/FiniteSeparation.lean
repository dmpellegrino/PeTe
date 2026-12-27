import LPChunks.Main00

namespace PTInterlace

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A test in the undilated symmetric body sees an error at most
one quarter of the inverse dilation at a single projection. -/
theorem projection_test_error (K : Set E) (R : ℝ) (a v y : E)
    (ha : ‖a‖ ≤ 1) (hR : 0 < R)
    (hc : Convex ℝ ((fun w : E => R • w) '' K))
    (hv : v ∈ (fun w : E => R • w) '' K)
    (hm : ‖a-v‖ = ⨅ w : ((fun w : E => R • w) '' K), ‖a-(w : E)‖)
    (hy : y ∈ K) (hny : -y ∈ K) :
    |⟪a,y⟫ - ⟪v,y⟫| ≤ 1/(4*R) := by
  have hd : ⟪a-v,v⟫ ≤ ‖a‖*‖v‖-‖v‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    exact sub_le_sub (real_inner_le_norm a v) le_rfl
  rw [← inner_sub_left]
  exact (projection_scaled_abs_support _ a y v R hR hc hv hm
    ⟨y,hy,rfl⟩ ⟨-y,hny,rfl⟩).trans
    (multiplier_bound _ _ _ _ R ha (norm_nonneg _) hR hd (div_mul_cancel₀ _ hR.ne')).2

/-- The finite list of 2J projections suffices for the separation estimate.
Beyond it the body is the whole space and the nearest point is a itself. -/
theorem finite_projection_separation {J : ℕ} (hJ : 0 < J)
    (K : Fin (2*J) → Set E) (R : ℕ → ℝ) (a : E) (v : Fin (2*J) → E)
    (ha : ‖a‖ ≤ 1) (hR : ∀ m, 0 < R m) (hr : ∀ m, R (m+1) = 2*R m)
    (hmono : Monotone K) (hsym : ∀ m z, z ∈ K m → -z ∈ K m)
    (hz : ∀ m, (0 : E) ∈ K m)
    (hc : ∀ m : Fin (2*J), Convex ℝ ((fun w : E => R m.val • w) '' K m))
    (hv : ∀ m, v m ∈ (fun w : E => R m.val • w) '' K m)
    (hm : ∀ m, ‖a-v m‖ = ⨅ w : ((fun w : E => R m.val • w) '' K m), ‖a-(w : E)‖) :
    ‖(1/2 : ℝ) •
      ((1/(J : ℝ)) • (∑ j : Fin J, v ⟨2*j.val,by omega⟩) -
       (1/(J : ℝ)) • (∑ j : Fin J, v ⟨2*j.val+1,by omega⟩))‖ ≤
      Real.sqrt 3/(2*(J : ℝ)) := by
  let H := fun m : ℕ => if h : m < 2*J then K ⟨m,h⟩ else Set.univ
  let x := fun m : ℕ => if h : m < 2*J then v ⟨m,h⟩ else a
  let z : ℕ → E := fun m => Nat.casesOn m 0 x
  have hH : Monotone H := by
    intro m n h
    by_cases hn : n < 2*J
    · have hm' : m < 2*J := by omega
      simp only [H,dif_pos hn,dif_pos hm']
      exact hmono (show (⟨m,hm'⟩ : Fin (2*J)) ≤ ⟨n,hn⟩ from h)
    · simp [H,hn]
  have hs : ∀ m b, b ∈ H m → -b ∈ H m := by
    intro m b
    by_cases h : m < 2*J
    · simp only [H,dif_pos h]
      exact hsym _ _
    · simp [H,h]
  have h0 : ∀ m, (0:E) ∈ H m := by
    intro m
    by_cases h : m < 2*J <;> simp [H,h,hz]
  let C := fun m : ℕ => (fun w : E => R m • w) '' H m
  have hall (m : ℕ) (h : ¬m < 2*J) : C m = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    exact ⟨(R m)⁻¹ • b,by simp [H,h],by simp [smul_smul,(hR m).ne']⟩
  have hc' (m : ℕ) : Convex ℝ (C m) := by
    by_cases h : m < 2*J
    · simp only [C,H,dif_pos h]
      exact hc ⟨m,h⟩
    · rw [hall m h]
      exact convex_univ
  have hv' (m : ℕ) : z (m+1) ∈ C m := by
    change x m ∈ C m
    by_cases h : m < 2*J
    · simp only [C,H,x,dif_pos h]
      exact hv ⟨m,h⟩
    · rw [hall m h]
      exact Set.mem_univ _
  have hm' (m : ℕ) : ‖a-z (m+1)‖ = ⨅ w : C m, ‖a-(w : E)‖ := by
    change ‖a-x m‖ = _
    by_cases h : m < 2*J
    · have he : C m = (fun w : E => R m • w) '' K ⟨m,h⟩ := by simp [C,H,h]
      rw [he,show x m = v ⟨m,h⟩ from dif_pos h]
      exact hm ⟨m,h⟩
    · apply (norm_eq_iInf_iff_real_inner_le_zero (hc' m) (hv' m)).2
      intro b _
      change ⟪a-x m,b-x m⟫ ≤ 0
      simp [x,h]
  have hsep := nested_projection_separation H R a z J hJ ha rfl hR hr hH hs h0 hc' hv' hm'
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hsep
  have even (j : Fin J) : z (2*j.val+1) = v ⟨2*j.val,by omega⟩ := by
    change x _ = _
    exact dif_pos (by omega)
  have odd (j : Fin J) : z (2*j.val+2) = v ⟨2*j.val+1,by omega⟩ := by
    change x _ = _
    exact dif_pos (by omega)
  simp_rw [even,odd] at hsep
  exact hsep

#print axioms projection_test_error
#print axioms finite_projection_separation

/-- Exact agreement of the two conventions for the test mean. -/
theorem parity_test_mean {J : ℕ} (v : Fin (2*J) → E) (y : E) :
    let U := (1/(J : ℝ)) • (∑ j : Fin J, v ⟨2*j.val,by omega⟩)
    let V := (1/(J : ℝ)) • (∑ j : Fin J, v ⟨2*j.val+1,by omega⟩)
    ⟪(1/2 : ℝ) • (U+V),y⟫ =
      ⟪(1/((2*J : ℕ) : ℝ)) • (∑ m, v m),y⟫ := by
  intro U V
  let f := fun n : ℕ => if h : n < 2*J then ⟪v ⟨n,h⟩,y⟫ else 0
  have he := paired_real_sum f J
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,Finset.sum_add_distrib] at he
  have h0 (j : Fin J) : f (2*j.val) = ⟪v ⟨2*j.val,by omega⟩,y⟫ := dif_pos (by omega)
  have h1 (j : Fin J) : f (2*j.val+1) = ⟪v ⟨2*j.val+1,by omega⟩,y⟫ := dif_pos (by omega)
  have h2 (m : Fin (2*J)) : f m.val = ⟪v m,y⟫ := dif_pos m.isLt
  simp_rw [h0,h1,h2] at he
  simp only [U,V,real_inner_smul_left,inner_add_left,sum_inner,Nat.cast_mul,Nat.cast_ofNat]
  rw [← he]
  ring

theorem full_mean_test_error {N : ℕ} (hN : 0 < N) (v : Fin N → E)
    (a y : E) (e : ℝ) (h : ∀ m, |⟪a,y⟫-⟪v m,y⟫| ≤ e) :
    |⟪a,y⟫-⟪(1/(N : ℝ)) • (∑ m, v m),y⟫| ≤ e := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [real_inner_smul_left,sum_inner]
  have he : ⟪a,y⟫-1/(N:ℝ)*(∑ m, ⟪v m,y⟫) =
      (∑ m, (⟪a,y⟫-⟪v m,y⟫))/(N:ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    exact mul_comm _ _
  rw [he,abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun m _ => h m)

#print axioms parity_test_mean
#print axioms full_mean_test_error

end PTInterlace

