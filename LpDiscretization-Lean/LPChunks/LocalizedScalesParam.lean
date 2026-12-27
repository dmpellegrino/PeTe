import LPChunks.LocalizedIterationParam

namespace PTHeight
open scoped BigOperators RealInnerProductSpace
variable {M d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Concrete depth, projection count, scales and uniform list error
at one resolution. The residual test is eliminated at the final depth. -/
theorem localized_lists_param (H : AnalyticStageContract M d) (x : Fin M → E) (a p R u ω : ℝ)
    (hM : 0 < M) (ha : 0 < a) (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < ω) (hw1 : ω ≤ 1/2)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    let n := ⌈1/a⌉₊
    let J := ⌈2*u^(-a)⌉₊
    let s := layerRadius a u
    let q := fun t : ℕ => (16*(J:ℝ))^t*p
    let Z := layerMoment J a u ω R
    ∃ (I : Finset (Fin M)) (L : ℕ → ColumnLayer M),
      (1-(n:ℝ)*ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ t < n, I ⊆ (L t).labels ∧ (L t).Valid u
        (1+(stageBudget J ω u (s t) (Z t)/u^2)^(8*q t*(J:ℝ)))) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪x i,y⟫|^p) ≤ R^p →
        ∃ c : ℕ → ColumnList M, (∀ t < n, (c t).Valid (L t) ((s t)^2/u^2)) ∧
          ∀ j ∈ I, |⟪x j,y⟫-(∑ t ∈ Finset.range n, (c t).eval (L t) j)| ≤ (5*n+1)*u := by
  intro n J s q Z
  have hj : 2*u^(-a) ≤ (J:ℝ) := Nat.le_ceil _
  have hjp : 0 < (J:ℝ) := lt_of_lt_of_le (by positivity) hj
  have hJ : 0 < J := Nat.cast_pos.mp hjp
  have hj1 : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hscale : Real.sqrt 3 ≤ u^a*(J:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hu.le a)
    rw [Real.rpow_neg hu.le] at h
    have hh : u^a*(2*(u^a)⁻¹) = 2 := by field_simp
    rw [hh] at h
    exact (show Real.sqrt 3 ≤ 2 by norm_num [Real.sqrt_le_iff]).trans h
  have hs (t) (ht : t < n) : u ≤ s t ∧ s t ≤ 1 ∧ Real.sqrt 3*s t/(J:ℝ) ≤ s (t+1) := by
    have ht' : (t:ℝ) < 1/a := Nat.lt_ceil.mp ht
    have hta := (lt_div_iff₀ ha).mp ht'
    refine ⟨?_,Real.rpow_le_one hu.le hu1 (by positivity : 0 ≤ a*(t:ℝ)),?_⟩
    · exact (Real.rpow_one u).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hu hu1 (by linarith))
    · apply (div_le_iff₀ hjp).mpr
      have heq : s (t+1) = s t*u^a := by
        simp only [s,layerRadius,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.rpow_add hu]
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hu.le _)).trans_eq (by unfold s layerRadius; ring)
  have hq (t : ℕ) (_ : t < n) : 2 ≤ q t ∧ q (t+1) = 2*(8*q t*(J:ℝ)) := by
    refine ⟨hp.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by linarith))),?_⟩
    unfold q
    rw [pow_succ]
    ring
  have hz (t) : 1 ≤ Z t := by
    induction t with
    | zero => exact hR
    | succ t ih =>
      have hL : 1 ≤ max 2 (s t^2/(4*u)) := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)
      have hT := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 2*J-1)) hL
      have hP : 1 ≤ stageBudget J ω u (s t) (Z t) :=
        (stage_initial_radius_le _ _ _ _ _ hj1 hw hw1 ih hT hu hu1).1
      change 1 ≤ 4*stageBudget J ω u (s t) (Z t)/u
      exact (one_le_div hu).mpr (by linarith)
  have hz' (t) (_ : t < n) : 1 ≤ Z t ∧ Z (t+1) = 4*stageBudget J ω u (s t) (Z t)/u :=
    ⟨hz t,by simp only [Z,s,layerMoment]⟩
  have h0 (i) : ‖x i‖ ≤ s 0 := by simpa [s,layerRadius] using hx i
  obtain ⟨I,L,D,hI,hL,hD,hlist⟩ :=
    localized_iteration_param H x s q Z u ω hM hJ hu hw hw1 h0 n hs hq hz'
  refine ⟨I,L,hI,hL,?_⟩
  intro y hy htest
  obtain ⟨c,v,hc,hv,_,he⟩ := hlist y hy (by simpa [q,Z,layerMoment] using htest)
  refine ⟨c,hc,?_⟩
  intro j hj'
  have hn := (div_le_iff₀ ha).mp (show 1/a ≤ (n:ℝ) from Nat.le_ceil _)
  have hlast : s n ≤ u := (Real.rpow_le_rpow_of_exponent_ge hu hu1
    (show 1 ≤ a*(n:ℝ) by linarith)).trans_eq (Real.rpow_one u)
  have hres : |⟪D j,v⟫| ≤ u := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((hD j).trans hlast))
  have h := he j hj'
  have hh := abs_add_le (⟪x j,y⟫-(∑ t ∈ Finset.range n, (c t).eval (L t) j)-⟪D j,v⟫) ⟪D j,v⟫
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add h hres).trans_eq (by ring))

#print axioms localized_lists_param
end PTHeight

