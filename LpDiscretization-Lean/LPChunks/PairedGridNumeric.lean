import LPChunks.PairedConcreteColumnGrid

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs PTHeight PTPaired.BandSum
set_option maxHeartbeats 800000

/-- A mesh logarithm is absorbed by the existing negative power, with
a constant independent of the grid and the number of rows. -/
theorem pgm_mesh_log_le_power (a u : ℝ) (ha : 0 < a) (hu : 0 < u) :
    -Real.log u ≤ u^(-a)/a := by
  have hx : 0 < u^(-a) := Real.rpow_pos_of_pos hu _
  have h := Real.log_le_sub_one_of_pos hx
  rw [Real.log_rpow hu] at h
  apply (le_div_iff₀ ha).2
  nlinarith only [h]

/-- Total rounded list length: the logarithmic estimate is uniform
over the layers and the mesh, without a dependence on the ambient M. -/
theorem pgm_length_log_bound (n : ℕ) (a u : ℝ)
    (ha : 0 ≤ a) (hu : 0 < u) (hu1 : u ≤ 1) :
    let N := fun j : Fin n => ⌈(u^(a*(j.val:ℝ)))^2/u^2⌉₊
    Real.log (((∑ j, N j : ℕ):ℝ)+1) ≤
      Real.log (2*(n:ℝ)+1)-2*Real.log u := by
  classical
  intro N
  let T : ℝ := 1/u^2
  have hs : u^2 ≤ 1 := by
    nlinarith only [hu1,mul_nonneg hu.le (sub_nonneg.mpr hu1)]
  have hT : 1 ≤ T := by
    dsimp [T]
    exact (le_div_iff₀ (by positivity : 0 < u^2)).2 (by simpa using hs)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hN (j : Fin n) : (N j:ℝ) ≤ T+1 := by
    have hx0 : 0 ≤ u^(a*(j.val:ℝ)) := Real.rpow_nonneg hu.le _
    have hx1 : u^(a*(j.val:ℝ)) ≤ 1 :=
      Real.rpow_le_one hu.le hu1 (by positivity)
    have hx2 : (u^(a*(j.val:ℝ)))^2 ≤ 1 := by
      nlinarith only [hx1,mul_nonneg hx0 (sub_nonneg.mpr hx1)]
    have hd : (u^(a*(j.val:ℝ)))^2/u^2 ≤ T :=
      div_le_div_of_nonneg_right hx2 (sq_nonneg u)
    change (⌈(u^(a*(j.val:ℝ)))^2/u^2⌉₊:ℝ) ≤ T+1
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (u^(a*(j.val:ℝ)))^2/u^2)).le.trans
      (add_le_add_right hd 1)
  have hsum : ((∑ j, N j : ℕ):ℝ) ≤ (n:ℝ)*(T+1) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin n, (T+1) := sum_le_sum (fun j _ => hN j)
      _ = _ := by simp [sum_const,nsmul_eq_mul, mul_add]
  have hK : ((∑ j, N j : ℕ):ℝ)+1 ≤ (2*(n:ℝ)+1)*T := by
    have h := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    simp only [mul_one] at h
    nlinarith only [hsum,h,hT]
  calc
    _ ≤ Real.log ((2*(n:ℝ)+1)*T) := Real.log_le_log (by positivity) hK
    _ = _ := by
      rw [Real.log_mul (by positivity : (2*(n:ℝ)+1) ≠ 0) hT0.ne']
      dsimp [T]
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (pow_ne_zero _ hu.ne'),
        Real.log_one,Real.log_pow]
      ring

/-- The retained support cap contributes only a logarithm of the
moment budget and a logarithm of the inverse mesh. -/
theorem pgm_support_log_bound (B W D u p : ℝ)
    (hB : 0 ≤ B) (hW : 1 ≤ W) (hD : 1 ≤ D)
    (hu : 0 < u) (hu1 : u ≤ 1) (hp : 0 ≤ p)
    (hcap : B ≤ W*(D/u)^p) :
    Real.log ((⌈B⌉₊:ℝ)+1) ≤
      Real.log 3+Real.log W+p*(Real.log D-Real.log u) := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hdu : 1 ≤ D/u := (le_div_iff₀ hu).2 (by simpa using hu1.trans hD)
  have hP : 1 ≤ (D/u)^p := by
    calc
      (1:ℝ) = (1:ℝ)^p := (Real.one_rpow p).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one hdu hp
  have hR : 1 ≤ W*(D/u)^p := one_le_mul_of_one_le_of_one_le hW hP
  have hceil := (Nat.ceil_lt_add_one hB).le
  have hupper : (⌈B⌉₊:ℝ)+1 ≤ 3*(W*(D/u)^p) := by
    linarith only [hceil,hcap,hR]
  calc
    _ ≤ Real.log (3*(W*(D/u)^p)) := Real.log_le_log (by positivity) hupper
    _ = _ := by
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0)
        (mul_ne_zero hW0.ne' (Real.rpow_pos_of_pos (div_pos hD0 hu) _).ne'),
        Real.log_mul hW0.ne' (Real.rpow_pos_of_pos (div_pos hD0 hu) _).ne',
        Real.log_rpow (div_pos hD0 hu),Real.log_div hD0.ne' hu.ne', add_assoc]

/-- The dyadic discard charge itself has a uniform negative-power
majorant. The constant is independent of both grid indices. -/
theorem pgm_grid_discard_power_bound {l v : ℕ} (n : ℕ) (hn : 0 < n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (b : Fin l × Fin v) :
    let u := c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
    u ≤ 1 →
    -Real.log (pgm_gridDiscard n b) ≤
      (Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)*u^(-a) := by
  intro u hu1
  have hu : 0 < u := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  let X := u^(-a)
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [Real.rpow_neg hu.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu a)).2
      (Real.rpow_le_one hu.le hu1 ha.le)
  have hL : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log u = Real.log c-Real.log 256-
      ((b.1.val:ℝ)+(b.2.val:ℝ))*Real.log 2 := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    rw [Real.log_mul (mul_ne_zero hc.ne' (by positivity)) (by positivity),
      Real.log_mul hc.ne' (by positivity),
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),
      Real.log_mul (by norm_num : (256:ℝ) ≠ 0) (by positivity)]
    simp only [Real.log_one,Real.log_pow]
    ring
  have hidx : ((b.1.val:ℝ)+(b.2.val:ℝ)) ≤ (|Real.log c|-Real.log u)/Real.log 2 := by
    apply (le_div_iff₀ hL).2
    linarith only [hlog,le_abs_self (Real.log c),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256)]
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (b.1.val:ℝ)+1 by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (b.2.val:ℝ)+1 by positivity)
  have hneg : -Real.log u ≤ X/a := pgm_mesh_log_le_power a u ha hu
  have hconst : |Real.log c|+X/a ≤ (|Real.log c|+1/a)*X := by
    have hh := mul_le_mul_of_nonneg_left hX (abs_nonneg (Real.log c))
    simp only [mul_one] at hh
    calc
      _ ≤ |Real.log c| * X+X/a := add_le_add_right hh _
      _ = _ := by ring
  have hbase : 0 ≤ Real.log (512*(n:ℝ)) := by
    apply Real.log_nonneg
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    linarith only [hn1]
  have hbase' : Real.log (512*(n:ℝ)) ≤ Real.log (512*(n:ℝ))*X := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hX hbase
  rw [pgm_grid_discard_log n hn b]
  change _ ≤ (Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)*X
  calc
    _ ≤ Real.log (512*(n:ℝ))+2*((b.1.val:ℝ)+(b.2.val:ℝ)) := by
      linarith only [h1,h2]
    _ ≤ Real.log (512*(n:ℝ))+2*((|Real.log c|-Real.log u)/Real.log 2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hidx (by norm_num)) _
    _ ≤ Real.log (512*(n:ℝ))*X+2*(((|Real.log c|+1/a)*X)/Real.log 2) := by
      apply add_le_add hbase'
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hL.le
      exact (by linarith only [hneg] : |Real.log c|-Real.log u ≤ |Real.log c|+X/a).trans hconst
    _ = _ := by ring

#print axioms pgm_mesh_log_le_power
#print axioms pgm_length_log_bound
#print axioms pgm_support_log_bound
#print axioms pgm_grid_discard_power_bound


theorem pgm_localized_discard_inputs (l v n : ℕ) (hn : 0 < n) :
    (∀ b : Fin l × Fin v, 0 < pgm_gridDiscard n b ∧ pgm_gridDiscard n b ≤ 1/2) ∧
    ∀ S : Finset (Fin l),
      (1-(n:ℝ)*(∑ b : Fin l × Fin v, pgm_gridDiscard n b))*(l:ℝ) ≤ (S.card:ℝ) →
      (((univ \ S).card:ℝ) ≤ (l:ℝ)/128) := by
  classical
  have hpos (b : Fin l × Fin v) : 0 < pgm_gridDiscard n b := by
    unfold pgm_gridDiscard pgm_discardWeight
    positivity
  have hs := pgm_grid_discard_sum l v n hn
  constructor
  · intro b
    refine ⟨hpos b, ?_⟩
    have hb : pgm_gridDiscard n b ≤ ∑ i : Fin l × Fin v, pgm_gridDiscard n i :=
      single_le_sum (f := fun i : Fin l × Fin v => pgm_gridDiscard n i)
        (fun i _ => (hpos i).le) (mem_univ b)
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
    have hmul := mul_le_mul_of_nonneg_right hn1 ((hpos b).le.trans hb)
    linarith only [hb, hmul, hs]
  · intro S hS
    have hsub : S ⊆ (univ : Finset (Fin l)) := subset_univ S
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_univ, Fintype.card_fin] at hcard
    have heq : ((univ \ S).card:ℝ) + (S.card:ℝ) = (l:ℝ) := by exact_mod_cast hcard
    have hmul := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg l : 0 ≤ (l:ℝ))
    linarith only [hS, hmul, heq]

theorem pgm_localized_mesh_choice (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ τ t : ℝ, 0 < τ → 0 < t →
      (5*(n:ℝ)+1)*(c*τ*t) = (τ*t/2^(n+1))/2 := by
  have h : 1 ≤ (2:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
  have hd : 1 ≤ (5*(n:ℝ)+1)*2^(n+1)*2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) h)
      (by norm_num)
  refine ⟨1/((5*(n:ℝ)+1)*2^(n+1)*2), by positivity, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).2 (by simpa using hd)
  · intro τ t _ _
    have hne : 5*(n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

#print axioms pgm_localized_discard_inputs
#print axioms pgm_localized_mesh_choice

theorem pgm_prefix_degree_order {n : ℕ} (g : ℕ → ℝ) (i j : Fin n)
    (hij : i.val ≤ j.val) :
    let D := fun k : Fin n => ∑ t : Fin n, if t.val ≤ k.val then ⌈g t.val⌉₊ else 0
    ⌈g i.val⌉₊ ≤ D i ∧ D i ≤ D j := by
  intro D
  constructor
  · have h := single_le_sum
      (f := fun t : Fin n => if t.val ≤ i.val then ⌈g t.val⌉₊ else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa only [le_refl, if_true] using h
  · apply sum_le_sum
    intro t _
    by_cases ht : t.val ≤ i.val
    · rw [if_pos ht, if_pos (ht.trans hij)]
    · rw [if_neg ht]
      exact Nat.zero_le _

theorem pgm_localized_moment_input (W p : ℝ) (hW : 1 ≤ W) (hp : 2 ≤ p) :
    W ≤ W^p := by
  calc
    W = W^(1:ℝ) := (Real.rpow_one W).symm
    _ ≤ W^p := Real.rpow_le_rpow_of_exponent_le hW (by linarith)

#print axioms pgm_prefix_degree_order
#print axioms pgm_localized_moment_input


theorem pgm_localized_valid_layers {M n : ℕ} (S : Finset (Fin M))
    (u : ℝ) (L : ℕ → ColumnLayer M) (g : ℕ → ℝ)
    (h : ∀ t, t < n → S ⊆ (L t).labels ∧ (L t).Valid u (g t)) :
    let D := fun k : Fin n => ∑ t : Fin n, if t.val ≤ k.val then ⌈g t.val⌉₊ else 0
    (∀ i j, i.val ≤ j.val → D i ≤ D j) ∧
    (∀ j : Fin n, S ⊆ (L j.val).labels) ∧
    (∀ j : Fin n, (L j.val).Valid u (D j:ℝ)) := by
  intro D
  refine ⟨fun i j hij => (pgm_prefix_degree_order g i j hij).2,
    fun j => (h j.val j.isLt).1, ?_⟩
  intro j
  obtain ⟨ha, hb, hc, hd⟩ := (h j.val j.isLt).2
  have hceil : ⌈g j.val⌉₊ ≤ D j := (pgm_prefix_degree_order g j j le_rfl).1
  have hdeg : g j.val ≤ (D j:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  refine ⟨ha, ?_, hc, hd⟩
  intro i hi
  obtain ⟨hi1, hi2, hi3⟩ := hb i hi
  exact ⟨hi1, hi2, hi3.trans hdeg⟩

theorem pgm_localized_valid_lists {M n : ℕ} (S : Finset (Fin M))
    (a u h : ℝ) (L : ℕ → ColumnLayer M) (z : Fin M → ℝ)
    (c : ℕ → ColumnList M)
    (hc : ∀ t, t < n → (c t).Valid (L t) ((layerRadius a u t)^2/u^2))
    (he : ∀ i ∈ S, |z i - ∑ t ∈ range n, (c t).eval (L t) i| ≤ (h/2^(n+1))/2) :
    ∃ lists : Fin n → ColumnList M,
      (∀ j : Fin n, (lists j).Valid (L j.val) (⌈(u^(a*(j.val:ℝ)))^2/u^2⌉₊:ℝ)) ∧
      (∀ i ∈ S, |z i - ∑ j : Fin n, (lists j).eval (L j.val) i| ≤ (h/2^(n+1))/2) := by
  refine ⟨fun j => c j.val, ?_, ?_⟩
  · intro j
    obtain ⟨hx, hy, hz⟩ := hc j.val j.isLt
    exact ⟨hx, hy.trans (Nat.le_ceil _), hz⟩
  · intro i hi
    have hh := he i hi
    rw [← Fin.sum_univ_eq_sum_range] at hh
    exact hh

#print axioms pgm_localized_valid_layers
#print axioms pgm_localized_valid_lists

theorem pgm_alphabet_log_bound (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1+2/u^4) ≤ Real.log 3 - 4*Real.log u := by
  have h4 : u^4 ≤ 1 := pow_le_one₀ hu.le hu1
  calc
    _ ≤ Real.log (3/u^4) := by
      apply Real.log_le_log (by positivity)
      have hne : u^4 ≠ 0 := by positivity
      rw [← div_self hne, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [h4]) (by positivity)
    _ = _ := by
      rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (pow_ne_zero _ hu.ne'), Real.log_pow]
      norm_num

theorem pgm_grid_support_cap (n : ℕ) (h u W p : ℝ)
    (hu : 0 < u) (huh : u ≤ h) (hu1 : u ≤ 1) (hW : 1 ≤ W) (hp : 0 ≤ p) :
    Real.log ((⌈W / (((h/2^(n+1))/2)^p)⌉₊:ℝ)+1) ≤
      Real.log 3 + Real.log W + p*(Real.log ((2:ℝ)^(n+2))-Real.log u) := by
  have hh := hu.trans_le huh
  have hw := zero_lt_one.trans_le hW
  apply pgm_support_log_bound _ W (2^(n+2)) u p (by positivity) hW
    (one_le_pow₀ (by norm_num)) hu hu1 hp
  rw [div_eq_mul_inv W, ← Real.inv_rpow (by positivity : 0 ≤ h/2^(n+1)/2)]
  apply mul_le_mul_of_nonneg_left _ hw.le
  apply Real.rpow_le_rpow (by positivity) _ hp
  calc
    _ = (2:ℝ)^(n+2)/h := by rw [pow_succ (2:ℝ) (n+1)]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hu huh

#print axioms pgm_alphabet_log_bound
#print axioms pgm_grid_support_cap


theorem pgm_localized_column_charge {n : ℕ} (hn : 0 < n)
    (a h u W p : ℝ) (ha : 0 ≤ a) (hu : 0 < u) (huh : u ≤ h)
    (hu1 : u ≤ 1) (hW : 1 ≤ W) (hp : 0 ≤ p)
    (g : ℕ → ℝ) (j : Fin n) :
    let D := fun k : Fin n => ∑ t : Fin n, if t.val ≤ k.val then ⌈g t.val⌉₊ else 0
    let N := fun k : Fin n => ⌈(u^(a*(k.val:ℝ)))^2/u^2⌉₊
    let B := W / (((h/2^(n+1))/2)^p)
    rootedLayerWeight (refinedColumnWeight hn u B N D) n j ≤
      (2:ℝ)^n * (Real.log 2 + 2*Real.log (2*(n:ℝ)+1) + Real.log ((D j:ℝ)+1) +
        2*Real.log 3 + Real.log W + p*Real.log ((2:ℝ)^(n+2)) -
        (8+p)*Real.log u) := by
  intro D N B
  refine (pgm_concrete_charge_bound hn u B hu N D
    (fun i k hik => (pgm_prefix_degree_order g i k hik).2) j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlen : Real.log (((∑ k, N k : ℕ):ℝ)+1) ≤ Real.log (2*(n:ℝ)+1)-2*Real.log u := pgm_length_log_bound n a u ha hu hu1
  have hcap := pgm_grid_support_cap n h u W p hu huh hu1 hW hp
  have halph := pgm_alphabet_log_bound u hu hu1
  dsimp only [B]
  linarith only [hlen, hcap, halph]

#print axioms pgm_localized_column_charge

theorem pgm_merged_log {r s : ℕ} {A : ℝ}
    (hr : Real.log ((r:ℝ)+1) ≤ A) (hs : Real.log ((s:ℝ)+1) ≤ A) :
    Real.log (((r+s:ℕ):ℝ)+1) ≤ Real.log 2 + A := by
  rw [Nat.cast_add]
  have hm : Real.log (max ((r:ℝ)+1) ((s:ℝ)+1)) ≤ A := by
    rcases le_total ((r:ℝ)+1) ((s:ℝ)+1) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc
    _ ≤ Real.log (2 * max ((r:ℝ)+1) ((s:ℝ)+1)) := by
      apply Real.log_le_log (by positivity)
      linarith only [le_max_left ((r:ℝ)+1) ((s:ℝ)+1),
        le_max_right ((r:ℝ)+1) ((s:ℝ)+1)]
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
      exact add_le_add_left hm _

#print axioms pgm_merged_log


/-- Uniform logarithmic estimate for the actual stage multiplier. -/
theorem pgm_stage_growth_log (J : ℕ) (u ω : ℝ) (hJ : 0 < J)
    (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < ω) (hw1 : ω ≤ 1) :
    Real.log (stageGrowthFactor J ω u) ≤
      Real.log 401 + Real.log (J:ℝ) - 2*Real.log ω +
        (2*(J:ℝ))*Real.log 2 - 3*Real.log u := by
  let V : ℝ := 1/u
  let F : ℝ := (J:ℝ)*ω^(-2:ℝ)*(2:ℝ)^(2*J)
  let A := stageUniformFactor J ω u
  have hV : 1 ≤ V := (le_div_iff₀ hu).2 (by simpa using hu1)
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hJ1 : (1:ℝ) ≤ (J:ℝ) := by exact_mod_cast hJ
  have hJ0 : 0 < (J:ℝ) := zero_lt_one.trans_le hJ1
  have hω : 1 ≤ ω^(-2:ℝ) := by
    rw [Real.rpow_neg hw.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hw _)).2
      (Real.rpow_le_one hw.le hw1 (by norm_num))
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hJ1 hω) (one_le_pow₀ (by norm_num))
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hmax : max 2 (1/(4*u)) ≤ 2*V := by
    apply max_le
    · linarith only [hV]
    · have he : 1/(4*u) = (1/4:ℝ)*V := by
        dsimp [V]; field_simp
      rw [he]
      linarith only [hV]
  have hpow : (2:ℝ)^(2*J-1) ≤ 2^(2*J) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hA : A ≤ 80*F*V := by
    change 40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*max 2 (1/(4*u))) ≤ _
    calc
      _ ≤ 40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J)*(2*V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hpow hmax (by positivity) (by positivity)
      _ = _ := by dsimp [F]; ring
  have hv2 : V^2 ≤ V^3 := by
    calc
      V^2 = V^2*1 := by ring
      _ ≤ V^2*V := mul_le_mul_of_nonneg_left hV (sq_nonneg V)
      _ = V^3 := by ring
  have hv3 : 1 ≤ V^3 := one_le_pow₀ hV
  have hfv : 1 ≤ F*V^3 := one_le_mul_of_one_le_of_one_le hF hv3
  have hT : stageGrowthFactor J ω u ≤ 401*(F*V^3) := by
    change 1+4*A/u+A/u^2 ≤ _
    have he : 1+4*A/u+A/u^2 = 1+4*A*V+A*V^2 := by
      dsimp [V]; field_simp
    rw [he]
    have h4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 4)) hV0.le
    have h2 := mul_le_mul_of_nonneg_right hA (sq_nonneg V)
    have h3 := mul_le_mul_of_nonneg_left hv2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 320) hF0.le)
    nlinarith only [h4,h2,h3,hfv]
  have hT0 : 0 < stageGrowthFactor J ω u := by
    unfold stageGrowthFactor stageUniformFactor; positivity
  calc
    _ ≤ Real.log (401*(F*V^3)) := Real.log_le_log hT0 hT
    _ = _ := by
      rw [Real.log_mul (by norm_num : (401:ℝ) ≠ 0)
        (mul_ne_zero hF0.ne' (pow_ne_zero _ hV0.ne')),
        Real.log_mul hF0.ne' (pow_ne_zero _ hV0.ne'),Real.log_pow]
      dsimp [F,V]
      rw [Real.log_mul (mul_ne_zero hJ0.ne'
        (Real.rpow_pos_of_pos hw _).ne') (by positivity),
        Real.log_mul hJ0.ne' (Real.rpow_pos_of_pos hw _).ne',
        Real.log_rpow hw,Real.log_pow,
        Real.log_div (by norm_num : (1:ℝ) ≠ 0) hu.ne',Real.log_one]
      push_cast
      ring

/-- Rounded projection count at the actual mesh. -/
theorem pgm_projection_count (a u : ℝ) (ha : 0 < a)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    let X := u^(-a)
    let J := ⌈2*X⌉₊
    1 ≤ X ∧ 0 < J ∧ (J:ℝ) ≤ 3*X := by
  intro X J
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [Real.rpow_neg hu.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hu _)).2
      (Real.rpow_le_one hu.le hu1 ha.le)
  have hJ : 2*X ≤ (J:ℝ) := Nat.le_ceil _
  have hJpos : (0:ℝ) < (J:ℝ) := by linarith only [hX,hJ]
  have hJ0 : 0 < J := by exact_mod_cast hJpos
  have hceil : (J:ℝ) ≤ 2*X+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (zero_le_one.trans hX))).le
  exact ⟨hX,hJ0,by linarith only [hceil,hX]⟩

#print axioms pgm_stage_growth_log
#print axioms pgm_projection_count


/-- At an actual grid cell the logarithm of the growth multiplier is
bounded by a fixed multiple of the inverse mesh power. The constant is
independent of both grid indices and of the number of rows. -/
theorem pgm_actual_stage_log {l v : ℕ} (n : ℕ) (hn : 0 < n)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (b : Fin l × Fin v) :
    let u := c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
    let X := u^(-a)
    let J := ⌈2*X⌉₊
    let ω := pgm_gridDiscard n b
    u ≤ 1 →
    Real.log (stageGrowthFactor J ω u) ≤
      (Real.log 401+3+2*(Real.log (512*(n:ℝ))+
        2*(|Real.log c|+1/a)/Real.log 2)+6*Real.log 2+3/a)*X := by
  intro u X J ω hu1
  have hu : 0 < u := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hr : 1 ≤ X ∧ 0 < J ∧ (J:ℝ) ≤ 3*X :=
    pgm_projection_count a u ha hu hu1
  obtain ⟨hX,hJ,hJcap⟩ := hr
  have hω : 0 < ω ∧ ω ≤ 1/2 :=
    (pgm_localized_discard_inputs l v n hn).1 b
  have hJ0 : (0:ℝ) < (J:ℝ) := by exact_mod_cast hJ
  have hjlog : Real.log (J:ℝ) ≤ 3*X := by
    have h := Real.log_le_sub_one_of_pos hJ0
    linarith only [h,hJcap]
  have hL := pgm_stage_growth_log J u ω hJ hu hu1 hω.1
    (hω.2.trans (by norm_num))
  have hd : -Real.log ω ≤ (Real.log (512*(n:ℝ))+
      2*(|Real.log c|+1/a)/Real.log 2)*X :=
    pgm_grid_discard_power_bound n hn a c ha hc b hu1
  have hm : -Real.log u ≤ X/a := pgm_mesh_log_le_power a u ha hu
  have hlog2 : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hj2 := mul_le_mul_of_nonneg_right hJcap hlog2
  have h401 : Real.log (401:ℝ) ≤ Real.log 401*X := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hX (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 401))
  calc
    _ ≤ Real.log 401+3*X+
        2*((Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)*X)+
        6*X*Real.log 2+3*(X/a) := by
      linarith only [hL,hjlog,hd,hm,hj2]
    _ ≤ Real.log 401*X+3*X+
        2*((Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)*X)+
        6*X*Real.log 2+3*(X/a) := by linarith only [h401]
    _ = _ := by ring

#print axioms pgm_actual_stage_log


/-- The actual integer prefix degrees satisfy the mesh-dependent bound
of Section 5. The moment input W may be used in place of W^(1/p);
the larger radius still gives a uniform logarithmic charge. -/
theorem pgm_actual_degree_log {l v n : ℕ} (hn : 0 < n)
    (a c W p : ℝ) (ha : 0 < a) (hc : 0 < c) (hW : 1 ≤ W)
    (hp : 0 ≤ p) (b : Fin l × Fin v) (j : Fin n) :
    let u := c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
    let X := u^(-a)
    let J := ⌈2*X⌉₊
    let ω := pgm_gridDiscard n b
    let H := 1+Real.log (2+W)
    let A := max 0 (Real.log 401+3+2*(Real.log (512*(n:ℝ))+
      2*(|Real.log c|+1/a)/Real.log 2)+6*Real.log 2+3/a)
    let C := Real.log (3*(n:ℝ)+1)+24*p*(48:ℝ)^n*(1+(n:ℝ)*A)
    let g := fun t : ℕ => 1+(stageBudget J ω u (layerRadius a u t)
      (layerMoment J a u ω W t)/u^2)^(8*((16*(J:ℝ))^t*p)*(J:ℝ))
    let D := ∑ t : Fin n, if t.val ≤ j.val then ⌈g t.val⌉₊ else 0
    u ≤ 1 → Real.log ((D:ℝ)+1) ≤ C*X^(j.val+1)*(H+X) := by
  intro u X J ω H A C g D hu1
  have hu : 0 < u := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  obtain ⟨hX,hJ,hJcap⟩ := pgm_projection_count a u ha hu hu1
  change 1 ≤ X at hX
  change 0 < J at hJ
  change (J:ℝ) ≤ 3*X at hJcap
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hω : 0 < ω := ((pgm_localized_discard_inputs l v n hn).1 b).1
  have hA : 0 ≤ A := le_max_left _ _
  have hT : Real.log (stageGrowthFactor J ω u) ≤ A*X :=
    (pgm_actual_stage_log n hn a c ha hc b hu1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hX0)
  have hH : 1 ≤ H := by
    have hh := Real.log_nonneg (show (1:ℝ) ≤ 2+W by linarith only [hW])
    dsimp [H]
    linarith only [hh]
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hWlog : Real.log W ≤ H := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hW)
      (show W ≤ 2+W by linarith)
    dsimp [H]
    linarith only [hh]
  have hj : (j.val:ℝ)+1 ≤ (n:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  let r := 8*((16*(J:ℝ))^j.val*p)*(J:ℝ)
  let B := 24*p*(48:ℝ)^n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbase : 16*(J:ℝ) ≤ 48*X := by linarith only [hJcap]
  have hpow : (16*(J:ℝ))^j.val ≤ (48*X)^j.val :=
    pow_le_pow_left₀ (by positivity) hbase _
  have hrbound : r ≤ B*X^(j.val+1) := by
    calc
      r ≤ 8*((48*X)^j.val*p)*(3*X) := by
        dsimp [r]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hp) (by norm_num)
        · exact hJcap
        · positivity
        · positivity
      _ = 24*p*(48:ℝ)^j.val*X^(j.val+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ B*X^(j.val+1) := by
        dsimp [B]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 48) j.isLt.le) (by positivity))
          (by positivity)
  have hsum : Real.log W+((j.val:ℝ)+1)*Real.log (stageGrowthFactor J ω u) ≤
      H+(n:ℝ)*A*X := by
    have ht := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ (j.val:ℝ)+1)
    have hj' := mul_le_mul_of_nonneg_right hj (mul_nonneg hA hX0)
    linarith only [ht,hj',hWlog]
  have hsum' : H+(n:ℝ)*A*X ≤ (1+(n:ℝ)*A)*(H+X) := by
    nlinarith only [hH0,hX0,show 0 ≤ (n:ℝ)*A*H by positivity]
  have hP : 1 ≤ X^(j.val+1) := one_le_pow₀ hX
  have hHX : 1 ≤ H+X := by linarith only [hH,hX]
  have hfac : 1 ≤ X^(j.val+1)*(H+X) :=
    one_le_mul_of_one_le_of_one_le hP hHX
  have hL : 0 ≤ Real.log (3*(n:ℝ)+1) := by
    apply Real.log_nonneg
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hL' : Real.log (3*(n:ℝ)+1) ≤
      Real.log (3*(n:ℝ)+1)*(X^(j.val+1)*(H+X)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfac hL
  have hdegree : Real.log ((D:ℝ)+1) ≤ Real.log (3*(n:ℝ)+1)+
      r*(Real.log W+((j.val:ℝ)+1)*Real.log (stageGrowthFactor J ω u)) :=
    localized_degree_prefix_log_bound J a u ω W p hJ ha hu hu1 hω hW hp j
  calc
    _ ≤ Real.log (3*(n:ℝ)+1)+r*((1+(n:ℝ)*A)*(H+X)) :=
      hdegree.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hsum.trans hsum') hr) _)
    _ ≤ Real.log (3*(n:ℝ)+1)*(X^(j.val+1)*(H+X))+
        (B*X^(j.val+1))*((1+(n:ℝ)*A)*(H+X)) :=
      add_le_add hL' (mul_le_mul_of_nonneg_right hrbound (by positivity))
    _ = _ := by dsimp [C,B]; ring

#print axioms pgm_actual_degree_log



/-- The actual rooted column charges have the uniform layerwise
majorant required by the simultaneous coloring construction. -/
theorem pgm_actual_column_charge {l v n : ℕ} (hn : 0 < n)
    (a c W p : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hW : 1 ≤ W) (hp : 0 ≤ p) (b : Fin l × Fin v) (j : Fin n) :
    let h := scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
    let u := c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
    let X := u^(-a)
    let J := ⌈2*X⌉₊
    let ω := pgm_gridDiscard n b
    let H := 1+Real.log (2+W)
    let A := max 0 (Real.log 401+3+2*(Real.log (512*(n:ℝ))+
      2*(|Real.log c|+1/a)/Real.log 2)+6*Real.log 2+3/a)
    let C := Real.log (3*(n:ℝ)+1)+24*p*(48:ℝ)^n*(1+(n:ℝ)*A)
    let F := Real.log 2+2*Real.log (2*(n:ℝ)+1)+2*Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
    let Q := (8+p)/a
    let K := max 0 F+1+Q
    let g := fun t : ℕ => 1+(stageBudget J ω u (layerRadius a u t)
      (layerMoment J a u ω W t)/u^2)^(8*((16*(J:ℝ))^t*p)*(J:ℝ))
    let D := fun k : Fin n => ∑ t : Fin n, if t.val ≤ k.val then ⌈g t.val⌉₊ else 0
    let N := fun k : Fin n => ⌈(u^(a*(k.val:ℝ)))^2/u^2⌉₊
    let B := W / (((h/2^(n+1))/2)^p)
    u ≤ 1 →
    rootedLayerWeight (refinedColumnWeight hn u B N D) n j ≤
      (2:ℝ)^n*(C+K)*X^(j.val+1)*(H+X) := by
  intro h u X J ω H A C F Q K g D N B hu1
  have hu : 0 < u := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hh : 0 < h := by
    dsimp [h,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have huh : u ≤ h := by
    have he : u = c*h := by dsimp [u,h]; ring
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hh.le
  have hX : 1 ≤ X := (pgm_projection_count a u ha hu hu1).1
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH : 1 ≤ H := by
    have hh' := Real.log_nonneg (show (1:ℝ) ≤ 2+W by linarith only [hW])
    dsimp [H]
    linarith only [hh']
  have hHX : 1 ≤ H+X := by linarith only [hH,hX]
  have hHX0 : 0 ≤ H+X := zero_le_one.trans hHX
  have hlogW : Real.log W ≤ H := by
    have hw' := Real.log_le_log (zero_lt_one.trans_le hW) (show W ≤ 2+W by linarith)
    dsimp [H]
    linarith only [hw']
  have hdeg : Real.log ((D j:ℝ)+1) ≤ C*X^(j.val+1)*(H+X) :=
    pgm_actual_degree_log hn a c W p ha hc hW hp b j hu1
  have hq0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : -(8+p)*Real.log u ≤ Q*X := by
    calc
      _ = (8+p)*(-Real.log u) := by ring
      _ ≤ (8+p)*(X/a) := mul_le_mul_of_nonneg_left
        (pgm_mesh_log_le_power a u ha hu) (by positivity)
      _ = _ := by dsimp [Q]; ring
  have hF : F ≤ max 0 F*(H+X) := (le_max_right 0 F).trans
    (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hHX (le_max_left 0 F))
  have hq' := mul_le_mul_of_nonneg_left (show X ≤ H+X by linarith only [hH]) hq0
  have hRest : F+Real.log W-(8+p)*Real.log u ≤ K*(H+X) := by
    calc
      _ ≤ max 0 F*(H+X)+(H+X)+Q*(H+X) := by
        linarith only [hF,hq,hq',hlogW,hX0]
      _ = _ := by dsimp [K]; ring
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (add_nonneg (le_max_left _ _) zero_le_one) hq0
  have hRest' : F+Real.log W-(8+p)*Real.log u ≤ K*X^(j.val+1)*(H+X) := by
    calc
      _ ≤ K*(H+X) := hRest
      _ ≤ X^(j.val+1)*(K*(H+X)) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 ≤ X^(j.val+1) from one_le_pow₀ hX) (mul_nonneg hK hHX0)
      _ = _ := by ring
  have hcol := pgm_localized_column_charge hn a h u W p ha.le hu huh hu1 hW hp g j
  change rootedLayerWeight (refinedColumnWeight hn u B N D) n j ≤ _ at hcol
  calc
    _ ≤ (2:ℝ)^n*(Real.log 2+2*Real.log (2*(n:ℝ)+1)+Real.log ((D j:ℝ)+1)+
        2*Real.log 3+Real.log W+p*Real.log ((2:ℝ)^(n+2))-(8+p)*Real.log u) := hcol
    _ ≤ (2:ℝ)^n*((C+K)*X^(j.val+1)*(H+X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [F] at hRest'
      linarith only [hdeg,hRest']
    _ = _ := by ring

#print axioms pgm_actual_column_charge


/-- Both merged-list and discard charges are controlled at the finer
mesh, with constants independent of the two grid indices. The previous
cell may also be absent (its support cap is then zero). -/
theorem pgm_actual_merged_inputs {l v : ℕ} (n : ℕ) (hn : 0 < n)
    (a c W p : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hW : 1 ≤ W) (hp : 0 ≤ p) (b b' : Fin l × Fin v) :
    let h := fun k : Fin l × Fin v => scalarDyadicResolution k.2.val*scalarDyadicHeight k.1.val
    let u := fun k : Fin l × Fin v => c*scalarDyadicResolution k.2.val*scalarDyadicHeight k.1.val
    let X := (u b)^(-a)
    let H := 1+Real.log (2+W)
    let N := fun k (j : Fin n) => ⌈((u k)^(a*(j.val:ℝ)))^2/(u k)^2⌉₊
    let cap := fun k => ⌈W / (((h k/2^(n+1))/2)^p)⌉₊
    let L := ∑ j, (N b j+N b' j)
    let F := 3*Real.log 2+Real.log (2*(n:ℝ)+1)+Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
    let A := max 0 F+1+(2+p)/a
    let B := max 0 (Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)
    u b ≤ u b' → u b' ≤ 1 →
    ∀ (e : ℕ), e ≤ cap b' →
      (Real.log 2+Real.log ((L:ℝ)+1)+Real.log (((cap b+e:ℕ):ℝ)+1) ≤
        (A+B)*X*(H+X)) ∧
      (-Real.log (pgm_gridDiscard n b) ≤ (A+B)*X*(H+X)) := by
  intro h u X H N cap L F A B huord hu1 e he
  have hu (k) : 0 < u k := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hh (k) : 0 < h k := by
    dsimp [h,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have huh (k) : u k ≤ h k := by
    have heq : u k = c*h k := by dsimp [u,h]; ring
    rw [heq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (hh k).le
  have hu0 := huord.trans hu1
  have hX : 1 ≤ X := (pgm_projection_count a (u b) ha (hu b) hu0).1
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hH : 1 ≤ H := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+W by linarith only [hW])
    dsimp [H]
    linarith only [hl]
  have hHX : 1 ≤ H+X := by linarith only [hH,hX]
  have hlogu := Real.log_le_log (hu b) huord
  have hlen (k : Fin l × Fin v) (hk : u k ≤ 1) :
      Real.log (((∑ j, N k j : ℕ):ℝ)+1) ≤
        Real.log (2*(n:ℝ)+1)-2*Real.log (u k) :=
    pgm_length_log_bound n a (u k) ha.le (hu k) hk
  have hl' : Real.log (((∑ j, N b' j : ℕ):ℝ)+1) ≤
      Real.log (2*(n:ℝ)+1)-2*Real.log (u b) := by
    linarith only [hlen b' hu1,hlogu]
  have hL : Real.log ((L:ℝ)+1) ≤ Real.log 2+
      (Real.log (2*(n:ℝ)+1)-2*Real.log (u b)) := by
    dsimp only [L]
    rw [Finset.sum_add_distrib]
    exact pgm_merged_log (hlen b hu0) hl'
  have hcap (k : Fin l × Fin v) (hk : u k ≤ 1) :
      Real.log ((cap k:ℝ)+1) ≤ Real.log 3+Real.log W+
        p*(Real.log ((2:ℝ)^(n+2))-Real.log (u k)) :=
    pgm_grid_support_cap n (h k) (u k) W p (hu k) (huh k) hk hW hp
  have hc' : Real.log ((cap b':ℝ)+1) ≤ Real.log 3+Real.log W+
      p*(Real.log ((2:ℝ)^(n+2))-Real.log (u b)) := by
    have hm := mul_le_mul_of_nonneg_left hlogu hp
    linarith only [hcap b' hu1,hm]
  have he' : Real.log ((e:ℝ)+1) ≤ Real.log ((cap b':ℝ)+1) :=
    Real.log_le_log (by positivity) (add_le_add_right (by exact_mod_cast he) 1)
  have hQ := pgm_merged_log (hcap b hu0) (he'.trans hc')
  have hWlog : Real.log W ≤ H := by
    have hh' := Real.log_le_log (zero_lt_one.trans_le hW) (show W ≤ 2+W by linarith)
    dsimp [H]
    linarith only [hh']
  let q := (2+p)/a
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : -(2+p)*Real.log (u b) ≤ q*X := by
    calc
      _ = (2+p)*(-Real.log (u b)) := by ring
      _ ≤ (2+p)*(X/a) := mul_le_mul_of_nonneg_left
        (pgm_mesh_log_le_power a (u b) ha (hu b)) (by positivity)
      _ = _ := by dsimp [q]; ring
  have hF : F ≤ max 0 F*(H+X) := (le_max_right 0 F).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hHX (le_max_left 0 F))
  have hq' := mul_le_mul_of_nonneg_left (show X ≤ H+X by linarith only [hH]) hq0
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact add_nonneg (add_nonneg (le_max_left _ _) zero_le_one) hq0
  have hB : 0 ≤ B := le_max_left _ _
  have hmerge : Real.log 2+Real.log ((L:ℝ)+1)+
      Real.log (((cap b+e:ℕ):ℝ)+1) ≤ A*(H+X) := by
    calc
      _ ≤ F+Real.log W-(2+p)*Real.log (u b) := by
        dsimp only [F]
        linarith only [hL,hQ]
      _ ≤ max 0 F*(H+X)+(H+X)+q*(H+X) := by
        linarith only [hF,hq,hq',hWlog,hX0]
      _ = _ := by dsimp only [A,q]; ring
  have hd : -Real.log (pgm_gridDiscard n b) ≤ B*X :=
    (pgm_grid_discard_power_bound n hn a c ha hc b hu0).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hX0)
  constructor
  · calc
      _ ≤ A*(H+X) := hmerge
      _ ≤ (A+B)*(X*(H+X)) := by
        have h1 := mul_le_mul_of_nonneg_right hX (show 0 ≤ H+X by linarith only [hHX])
        have h2 : H+X ≤ X*(H+X) := by simpa only [one_mul] using h1
        exact mul_le_mul (by linarith only [hB]) h2
          (by linarith only [hHX]) (by linarith only [hA,hB])
      _ = _ := by ring
  · calc
      _ ≤ B*X := hd
      _ ≤ (A+B)*(X*(H+X)) := by
        have h1 := mul_le_mul_of_nonneg_left hHX hX0
        have h2 : X ≤ X*(H+X) := by simpa only [mul_one] using h1
        exact mul_le_mul (by linarith only [hA]) h2 hX0 (by linarith only [hA,hB])
      _ = _ := by ring

#print axioms pgm_actual_merged_inputs


/-- Numerical constant of the assembled grid, uniform in the number of
rows, the moment scale and the test family. -/
noncomputable def pgm_gridConstant (a c p : ℝ) : ℝ :=
  let n := ⌈1/a⌉₊
  let A := max 0 (Real.log 401+3+2*(Real.log (512*(n:ℝ))+
      2*(|Real.log c|+1/a)/Real.log 2)+6*Real.log 2+3/a)
  let D0 := Real.log (3*(n:ℝ)+1)+24*p*(48:ℝ)^n*(1+(n:ℝ)*A)
  let F := Real.log 2+2*Real.log (2*(n:ℝ)+1)+2*Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
  let K0 := max 0 F+1+(8+p)/a
  let F' := 3*Real.log 2+Real.log (2*(n:ℝ)+1)+Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
  let A' := max 0 F'+1+(2+p)/a
  let B' := max 0 (Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)
  max 0 ((2:ℝ)^n*(D0+K0))+max 0 (A'+B')


/-- Integrated grid reduction: the numerical bounds and the global coloring
are discharged together. Only the simultaneous local column construction
is supplied by the caller. The constant is independent of W and M. -/
theorem pgm_assembled_column_grid {C : Type*} [Fintype C] {M : ℕ}
    (test : Finset (Fin M) → (Fin M → ℝ) → Prop)
    (a c p sigma : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hk : 0 < p/2-1-a) (hs : 2*a < sigma) :
    let C0 := pgm_gridConstant a c p
    0 ≤ C0 ∧ ∀ W : ℝ, 1 ≤ W →
      let n := ⌈1/a⌉₊
      let beta := 1/(2+sigma)
      let delta := 1-2*beta*(1+a)
      let X0 := (2:ℝ)^a
      let rho := (2:ℝ)^(-(p/2-1-a))
      let T := Real.sqrt (256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)*
        c^(-1-a)*(X0/(X0-1))*Real.sqrt (4/(1-rho^2))
      let J0 := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
      ∃ v : ℕ, ∀ (L : Fin M × Fin (v+1) → ℕ → ColumnLayer M)
        (S : Finset (Fin M)) (cost : C → Fin M → ℝ),
        let h := fun b : Fin M × Fin (v+1) =>
          scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
        let u := fun b : Fin M × Fin (v+1) =>
          c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
        let ω := fun b : Fin M × Fin (v+1) => pgm_gridDiscard n b
        let g := fun b (t : ℕ) =>
          let J := ⌈2*(u b)^(-a)⌉₊
          1+(stageBudget J (ω b) (u b) (layerRadius a (u b) t)
            (layerMoment J a (u b) (ω b) W t)/(u b)^2)^
              (8*((16*(J:ℝ))^t*p)*(J:ℝ))
        (∀ b, u b ≤ 1) →
        (∀ b t, t < n → S ⊆ (L b t).labels ∧ (L b t).Valid (u b) (g b t)) →
        (1-(n:ℝ)*(∑ b, ω b))*(M:ℝ) ≤ (S.card:ℝ) →
        ((Fintype.card C:ℝ) ≤ (M:ℝ)/128) →
        (∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
          ∀ b, ∃ lists : ℕ → ColumnList M,
            (∀ t, t < n → (lists t).Valid (L b t) ((layerRadius a (u b) t)^2/(u b)^2)) ∧
            (∀ i ∈ S, |z i-∑ t ∈ range n, (lists t).eval (L b t) i| ≤ (h b/2^(n+1))/2)) →
        ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
          4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
          (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
          (∀ i ∉ S, w i = 1) ∧
          ∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
            |∑ i, (w i-1)*|z i|^p|/W ≤
              (T*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J0/256+1)*W^(-beta) := by
  classical
  intro C0
  let n := ⌈1/a⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hp : 0 ≤ p := by linarith only [ha,hk]
  let A := max 0 (Real.log 401+3+2*(Real.log (512*(n:ℝ))+
      2*(|Real.log c|+1/a)/Real.log 2)+6*Real.log 2+3/a)
  let D0 := Real.log (3*(n:ℝ)+1)+24*p*(48:ℝ)^n*(1+(n:ℝ)*A)
  let F := Real.log 2+2*Real.log (2*(n:ℝ)+1)+2*Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
  let K0 := max 0 F+1+(8+p)/a
  let F' := 3*Real.log 2+Real.log (2*(n:ℝ)+1)+Real.log 3+
      p*Real.log ((2:ℝ)^(n+2))
  let A' := max 0 F'+1+(2+p)/a
  let B' := max 0 (Real.log (512*(n:ℝ))+2*(|Real.log c|+1/a)/Real.log 2)
  let U := max 0 ((2:ℝ)^n*(D0+K0))
  let V := max 0 (A'+B')
  have hU : 0 ≤ U := le_max_left _ _
  have hV : 0 ≤ V := le_max_left _ _
  have hC : 0 ≤ C0 := add_nonneg hU hV
  have hU' : (2:ℝ)^n*(D0+K0) ≤ C0 := (le_max_right 0 _).trans
    (by change U ≤ U+V; linarith only [hV])
  have hV' : A'+B' ≤ C0 := (le_max_right 0 _).trans
    (by change V ≤ U+V; linarith only [hU])
  refine ⟨hC,?_⟩
  intro W hW n' beta delta X0 rho T J0
  obtain ⟨v,hv⟩ := pgm_concrete_column_grid (C := C) (M := M) test
    a c p sigma W C0 ha hc hk hs hW hC
  refine ⟨v,?_⟩
  intro L S cost h u ω g hu1 hlocal hkeep hcost hreal
  let prev := fun b : Fin M × Fin (v+1) => (b.1, (⟨b.2.val-1,by omega⟩ : Fin (v+1)))
  let D := fun b (j : Fin n) => ∑ t : Fin n, if t.val ≤ j.val then ⌈g b t.val⌉₊ else 0
  let N := fun b (j : Fin n) => ⌈(u b^(a*(j.val:ℝ)))^2/(u b)^2⌉₊
  let B := fun b => W/(((h b/2^(n+1))/2)^p)
  let X := fun b => rootedLayerWeight (refinedColumnWeight hn (u b) (B b) (N b) (D b)) n
  let Z := fun b => (u b)^(-a)
  let H := 1+Real.log (2+W)
  let major := fun b (j : Fin n) => C0*(Z b)^(j.val+1)*(H+Z b)
  let E := fun b => if b.2.val = 0 then 0 else ⌈B (prev b)⌉₊
  have hu (b) : 0 < u b := by
    dsimp [u,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hh (b) : 0 < h b := by
    dsimp [h,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hH : 1 ≤ H := by
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+W by linarith only [hW])
    dsimp [H]
    linarith only [hl]
  have hZ (b) : 1 ≤ Z b := (pgm_projection_count a (u b) ha (hu b) (hu1 b)).1
  have hZ0 (b) : 0 ≤ Z b := zero_le_one.trans (hZ b)
  have hHZ (b) : 0 ≤ H+Z b := by linarith only [hH,hZ b]
  have hmajor0 (b) (j : Fin n) : 0 ≤ major b j := by
    dsimp only [major]
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (hZ0 b) _)) (hHZ b)
  have hvalid (b) :
      (∀ i j : Fin n, i.val ≤ j.val → D b i ≤ D b j) ∧
      (∀ j : Fin n, S ⊆ (L b j.val).labels) ∧
      (∀ j : Fin n, (L b j.val).Valid (u b) (D b j:ℝ)) :=
    pgm_localized_valid_layers S (u b) (L b) (g b) (hlocal b)
  have hmesh (b) : u b ≤ u (prev b) := by
    by_cases hb : b.2.val = 0
    · have heq : prev b = b := by
        apply Prod.ext
        · rfl
        · apply Fin.ext
          dsimp [prev]
          omega
      rw [heq]
    · have hres := pgm_previous_resolution b.2.val hb
      change scalarDyadicResolution (prev b).2.val =
        2*scalarDyadicResolution b.2.val at hres
      change c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val ≤
        c*scalarDyadicResolution (prev b).2.val*scalarDyadicHeight b.1.val
      rw [hres]
      have he : 0 ≤ scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val := (hh b).le
      nlinarith only [mul_nonneg hc.le he]
  have hZprev (b) : Z (prev b) ≤ Z b := by
    change (u (prev b))^(-a) ≤ (u b)^(-a)
    rw [Real.rpow_neg (hu (prev b)).le,Real.rpow_neg (hu b).le]
    simpa only [one_div] using one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos (hu b) a) (Real.rpow_le_rpow (hu b).le (hmesh b) ha.le)
  have hm_prev (b) (j : Fin n) : major (prev b) j ≤ major b j := by
    change C0*(Z (prev b))^(j.val+1)*(H+Z (prev b)) ≤ C0*(Z b)^(j.val+1)*(H+Z b)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hZ0 (prev b)) (hZprev b) _) hC)
      (add_le_add_left (hZprev b) H) (hHZ (prev b))
      (mul_nonneg hC (pow_nonneg (hZ0 b) _))
  have hX (b) (j : Fin n) : X b j ≤ major b j := by
    have hh' : X b j ≤ (2:ℝ)^n*(D0+K0)*(Z b)^(j.val+1)*(H+Z b) :=
      pgm_actual_column_charge hn a c W p ha hc hc1 hW hp b j (hu1 b)
    exact hh'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hU' (pow_nonneg (hZ0 b) _)) (hHZ b))
  have hY (b) (j : Fin n) :
      (if b.2.val = 0 then (fun _ : Fin n => 0) else X (prev b)) j ≤ major b j := by
    by_cases hb : b.2.val = 0
    · rw [if_pos hb]
      exact hmajor0 b j
    · rw [if_neg hb]
      exact (hX (prev b) j).trans (hm_prev b j)
  have hmerge (b) (j : Fin n) :
      (Real.log 2+Real.log (((∑ k, (N b k+N (prev b) k) : ℕ):ℝ)+1)+
        Real.log (((⌈B b⌉₊+E b:ℕ):ℝ)+1) ≤ major b j) ∧
      (-Real.log (ω b) ≤ major b j) := by
    have he : E b ≤ ⌈B (prev b)⌉₊ := by
      dsimp only [E]
      split <;> omega
    have haux : (Real.log 2+Real.log (((∑ k, (N b k+N (prev b) k) : ℕ):ℝ)+1)+
        Real.log (((⌈B b⌉₊+E b:ℕ):ℝ)+1) ≤ (A'+B')*Z b*(H+Z b)) ∧
        (-Real.log (ω b) ≤ (A'+B')*Z b*(H+Z b)) :=
      pgm_actual_merged_inputs n hn a c W p ha hc hc1 hW hp b (prev b)
        (hmesh b) (hu1 (prev b)) (E b) he
    have hpow : Z b ≤ (Z b)^(j.val+1) := by
      calc
        _ = (Z b)^1 := by simp
        _ ≤ _ := pow_le_pow_right₀ (hZ b) (by omega)
    have hm : (A'+B')*Z b*(H+Z b) ≤ major b j :=
      mul_le_mul_of_nonneg_right (mul_le_mul hV' hpow (hZ0 b) hC) (hHZ b)
    exact ⟨haux.1.trans hm,haux.2.trans hm⟩
  have hmask : ((univ \ S).card:ℝ) ≤ (M:ℝ)/128 :=
    (pgm_localized_discard_inputs M (v+1) n hn).2 S hkeep
  have hreal' (z : Fin M → ℝ) (hz : test S z) (hz1 : ∀ i, |z i| ≤ 1)
      (hzW : (∑ i, |z i|^p) ≤ W) (b) :
      ∃ lists : Fin n → ColumnList M,
        (∀ j, (lists j).Valid (L b j.val) (N b j:ℝ)) ∧
        (∀ i ∈ S, |z i-∑ j : Fin n, (lists j).eval (L b j.val) i| ≤ (h b/2^(n+1))/2) := by
    obtain ⟨lists,h1,h2⟩ := hreal z hz hz1 hzW b
    exact pgm_localized_valid_lists S a (u b) (h b) (L b) z lists h1 h2
  exact hv (fun b j => L b j.val) D S cost hu1
    (fun b => (hvalid b).2.2) (fun b => (hvalid b).2.1)
    (fun b => (hvalid b).1) hX hY (fun b j => (hmerge b j).1)
    (fun b j => (hmerge b j).2) hcost hmask hreal'

#print axioms pgm_assembled_column_grid

end PTPairedGrid

