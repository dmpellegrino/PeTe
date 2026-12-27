import LPChunks.PairedNormalizedGrid
import LPChunks.RootedRefinedColumns

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs PTHeight PTPaired.BandSum

set_option maxHeartbeats 800000

/-- The relative discrepancy uses an upper moment budget. In particular
the retained-set truncation can have strictly smaller moment than W. -/
theorem pgm_bounded_moment_grid {I : Type*} [Fintype I]
    (p a sigma W A : ℝ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hs : 2*a < sigma)
    (hW : 1 ≤ W) (hA : 0 ≤ A) :
    let m := Fintype.card I
    let b := 1/(2+sigma)
    let delta := 1-2*b*(1+a)
    let H := 1+Real.log (2+W)
    let X := (2:ℝ)^a
    let r := (2:ℝ)^(-(p/2-1-a))
    let C := A*(X/(X-1))*Real.sqrt (4/(1-r^2))
    let J := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
    ∃ v : ℕ, ∀ (chi z : I → ℝ) (x : ℕ → ℕ → I → ℝ),
      (∀ i, |chi i| ≤ 1) →
      (∀ i, |z i| ≤ 1) →
      (∑ i, |z i|^p) ≤ W →
      (∀ j ∈ range m, ∀ i, |x v j i-z i| ≤ scalarDyadicResolution v*scalarDyadicHeight j) →
      let E := fun j => ∑ i ∈ univ.filter
        (fun i => scalarDyadicHeight j/4 ≤ |z i| ∧ |z i| ≤ 3*scalarDyadicHeight j), |z i|^p
      let B := fun q j => (A*Real.sqrt H)*(scalarDyadicResolution q)^(-a)*
        ((scalarDyadicHeight j)^(p/2-1-a)*Real.sqrt (E j))
      (∀ j ∈ range m, |∑ i, chi i*powerBand p j (x 0 j i)| ≤ B 0 j) →
      (∀ q < v, ∀ j ∈ range m,
        |∑ i, chi i*(powerBand p j (x (q+1) j i)-powerBand p j (x q j i))| ≤ B (q+1) j) →
      |∑ i, chi i*|z i|^p|/W ≤
        (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256+1)*W^(-b) := by
  intro m b delta H X r C J
  have hX : 1 < X := Real.one_lt_rpow (by norm_num) ha
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg hA (div_nonneg (zero_lt_one.trans hX).le
      (sub_nonneg.mpr hX.le))) (Real.sqrt_nonneg _)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hden : 0 < 2+sigma := by linarith only [ha,hs]
  have hb1 : b ≤ 1 := by
    dsimp [b]
    apply (div_le_iff₀ hden).2
    linarith only [ha,hs]
  obtain ⟨v,hv⟩ := choose_relative_discrepancy_scale a sigma W C J ha hs hW hC hJ
  refine ⟨v,?_⟩
  intro chi z x hc hz hF hx E B h0 hstep
  have h := moment_full_explicit chi z x p a (A*Real.sqrt H) v m ha hk
    (mul_nonneg hA (Real.sqrt_nonneg _)) hc hx hz h0 hstep
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hk)
  have hrr : r^2 < 1 := by
    have hh := mul_nonneg hr0 (sub_nonneg.mpr hr1.le)
    nlinarith only [hr1,hh]
  have hfac : 0 ≤ 1/(1-r^2) := div_nonneg (by norm_num) (sub_nonneg.mpr hrr.le)
  have hX0 : 0 ≤ X := (zero_lt_one.trans hX).le
  have hXm : 0 ≤ X-1 := sub_nonneg.mpr hX.le
  have hcoef0 : 0 ≤ ((A*Real.sqrt H)*(256:ℝ)^a)*(X^(v+1)/(X-1)) := by positivity
  have hterm0 : 0 ≤ (2*(⌈p⌉₊:ℝ))*scalarDyadicResolution v*(4:ℝ)^p := by
    unfold scalarDyadicResolution
    positivity
  have hsum4 : 4*(∑ i, |z i|^p) ≤ 4*W :=
    mul_le_mul_of_nonneg_left hF (by norm_num)
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum4 hfac)
  have h' : |∑ i, chi i*|z i|^p| ≤
      ((A*Real.sqrt H)*(256:ℝ)^a)*(X^(v+1)/(X-1))*
        Real.sqrt ((1/(1-r^2))*(4*W)) +
        (2*(⌈p⌉₊:ℝ))*scalarDyadicResolution v*(4:ℝ)^p*(4*W) +
        (Fintype.card I:ℝ)*(scalarDyadicHeight m)^p :=
    h.trans (add_le_add_right (add_le_add
      (mul_le_mul_of_nonneg_left hroot hcoef0)
      (mul_le_mul_of_nonneg_left hsum4 hterm0)) _)
  have hcoef := moment_grid_coefficient a (p/2-1-a) A W v ha hk hW
  change ((A*Real.sqrt H)*(256:ℝ)^a)*(X^(v+1)/(X-1))*
      Real.sqrt ((1/(1-r^2))*(4*W)) =
      C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*H) at hcoef
  rw [hcoef] at h'
  have hterm : (2*(⌈p⌉₊:ℝ))*scalarDyadicResolution v*(4:ℝ)^p*(4*W) =
      J*scalarDyadicResolution v*W := by dsimp [J]; ring
  rw [hterm] at h'
  let T := C*(scalarDyadicResolution v)^(-a)*Real.sqrt (W*H)+J*scalarDyadicResolution v*W
  have ht : |∑ i, chi i*|z i|^p| ≤ T+1 :=
    h'.trans (add_le_add_left (finite_height_tail_bound m p (by linarith only [ha,hk])) T)
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have hone : 1/W ≤ W^(-b) := by
    have hh := Real.rpow_le_rpow_of_exponent_le hW (show (-1:ℝ) ≤ -b by linarith only [hb1])
    simpa only [Real.rpow_neg_one,one_div] using hh
  calc
    _ ≤ (T+1)/W := div_le_div_of_nonneg_right ht hW0.le
    _ = T/W+1/W := add_div _ _ _
    _ ≤ (C*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256)*W^(-b)+W^(-b) :=
      add_le_add hv hone
    _ = _ := by ring

#print axioms pgm_bounded_moment_grid

/-- The tests may depend on the retained set, and the moment may be smaller
than the fixed upper budget W. -/
theorem pgm_bounded_test_family {C : Type*} [Fintype C] {M : ℕ}
    (test : Finset (Fin M) → (Fin M → ℝ) → Prop) (a c p sigma W C0 : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < p/2-1-a)
    (hs : 2*a < sigma) (hW : 1 ≤ W) (hC0 : 0 ≤ C0) :
    let n := ⌈1/a⌉₊
    let H := 1+Real.log (2+W)
    let A0 := Real.sqrt (256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)*c^(-1-a)
    let beta := 1/(2+sigma)
    let delta := 1-2*beta*(1+a)
    let X0 := (2:ℝ)^a
    let rho := (2:ℝ)^(-(p/2-1-a))
    let T := A0*(X0/(X0-1))*Real.sqrt (4/(1-rho^2))
    let J := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
    ∃ v : ℕ, ∀
      (F G : Fin M × Fin (v+1) → Fin M → Finset (ProfiledRecord (Fin M) (Fin n)))
      (X Y : Fin M × Fin (v+1) → Fin n → ℝ)
      (D E : Fin M × Fin (v+1) → ℕ) (wmesh : Fin M × Fin (v+1) → ℝ)
      (S : Finset (Fin M)) (cost : C → Fin M → ℝ),
      let t := fun b : Fin M × Fin (v+1) => scalarDyadicHeight b.1.val
      let tau := fun b : Fin M × Fin (v+1) => scalarDyadicResolution b.2.val
      let mesh := fun b => c*tau b*t b
      let N := fun b (j : Fin n) => ⌈(mesh b^(a*(j.val:ℝ)))^2/(mesh b)^2⌉₊
      let P := fun b (j : Fin n) => ⌈(wmesh b^(a*(j.val:ℝ)))^2/(wmesh b)^2⌉₊
      let K := fun b => ∑ j, (N b j+P b j)
      let Q := fun b => D b+E b
      let major := fun b (j : Fin n) =>
        C0*((mesh b)^(-a))^(j.val+1)*(H+(mesh b)^(-a))
      (∀ b, mesh b ≤ 1) →
      (∀ b, mesh b ≤ wmesh b) →
      (∀ b i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (X b) r.2) ≤ 1) →
      (∀ b i, ∑ r ∈ G b i, Real.exp (-pgm_profileCost (Y b) r.2) ≤ 1) →
      (∀ b i, ∀ r ∈ F b i, r.2 ≠ 0) →
      (∀ b i, ∀ r ∈ G b i, r.2 ≠ 0) →
      (∀ b j, X b j ≤ major b j) →
      (∀ b j, Y b j ≤ major b j) →
      (∀ b j, Real.log 2+Real.log ((K b:ℝ)+1)+Real.log ((Q b:ℝ)+1) ≤ major b j) →
      (∀ b j, -Real.log (pgm_gridDiscard n b) ≤ major b j) →
      ((Fintype.card C:ℝ) ≤ (M:ℝ)/128) →
      (((univ \ S).card:ℝ) ≤ (M:ℝ)/128) →
      (∀ b : Fin M × Fin (v+1), b.2.val ≠ 0 →
        let d : Fin M × Fin (v+1) := (b.1, ⟨b.2.val-1, by omega⟩)
        G b = F d ∧ P b = N d ∧ E b = D d) →
      (∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
        ∀ b, ∃ U, pgm_realizedInput (F b) (N b) (D b) U ∧
          ∀ i, |(∑ r ∈ U, r.1 i)-z i| ≤ tau b*t b) →
      ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
        4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
        (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
        (∀ i ∉ S, w i = 1) ∧
        ∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
          |∑ i, (w i-1)*|z i|^p|/W ≤
            (T*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256+1)*W^(-beta) := by
  classical
  intro n H A0 beta delta X0 rho T J
  have hp : 1 < p := by linarith only [ha,hk]
  have hH : 1 ≤ H := by
    have h := Real.log_nonneg (show (1:ℝ) ≤ 2+W by linarith only [hW])
    dsimp [H]
    linarith only [h]
  have hA0 : 0 ≤ A0 := by dsimp [A0]; positivity
  have hBC : 0 ≤ pgm_bandEnergyConstant p := by
    unfold pgm_bandEnergyConstant
    positivity
  have hcoef : Real.sqrt (256*(n:ℝ)*(2*C0)*H*pgm_bandEnergyConstant p)*c^(-1-a) =
      A0*Real.sqrt H := by
    rw [show 256*(n:ℝ)*(2*C0)*H*pgm_bandEnergyConstant p =
        (256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)*H by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)]
    dsimp [A0]
    ring
  obtain ⟨v,hv⟩ := pgm_bounded_moment_grid (I := Fin M)
    p a sigma W A0 ha hk hs hW hA0
  simp only [Fintype.card_fin] at hv
  refine ⟨v,?_⟩
  intro F G X Y D E wmesh S cost t tau mesh N P K Q major
    hu1 huw hF hG hnF hnG hX hY hmerge hq hcost hmask hprev hreal
  obtain ⟨w,hw,hwcard,hwcost,hwS,hcell⟩ :=
    pgm_common_power_band_scaled M (v+1) a c p C0 H ha hc hp hC0 hH
      F G X Y D E wmesh S cost hu1 huw hF hG hnF hnG hX hY hmerge hq hcost hmask
  refine ⟨w,hw,hwcard,hwcost,hwS,?_⟩
  intro z htest hz hFz
  choose R hR herr using hreal z htest hz hFz
  let x := fun (q j : ℕ) (i : Fin M) =>
    if h : j < M ∧ q < v+1 then
      ∑ r ∈ R (⟨j,h.1⟩,⟨q,h.2⟩), r.1 i
    else 0
  have hxcell (b : Fin M × Fin (v+1)) (i : Fin M) :
      x b.2.val b.1.val i = ∑ r ∈ R b, r.1 i := by
    dsimp only [x]
    exact dif_pos (And.intro b.1.isLt b.2.isLt)
  have happrox (q : ℕ) (hq : q ≤ v) (j : ℕ) (hj : j < M) (i : Fin M) :
      |x q j i-z i| ≤ scalarDyadicResolution q*scalarDyadicHeight j := by
    let b : Fin M × Fin (v+1) := (⟨j,hj⟩,⟨q,by omega⟩)
    change |x b.2.val b.1.val i-z i| ≤ tau b*t b
    rw [hxcell b i]
    exact herr b i
  have hrecords (b : Fin M × Fin (v+1)) :
      ∃ U V, pgm_realizedInput (F b) (N b) (D b) U ∧
        pgm_realizedInput (G b) (P b) (E b) V ∧
        (∀ i, (∑ r ∈ U, r.1 i) = x b.2.val b.1.val i) ∧
        (∀ i, (∑ r ∈ V, r.1 i) =
          if b.2.val = 0 then 0 else x (b.2.val-1) b.1.val i) := by
    by_cases hb : b.2.val = 0
    · refine ⟨R b,∅,hR b,?_,fun i => (hxcell b i).symm,?_⟩
      · refine ⟨?_,?_,?_,?_,∅,?_,?_⟩ <;> simp
      · intro i
        simp [hb]
    · let d : Fin M × Fin (v+1) := (b.1,⟨b.2.val-1,by omega⟩)
      obtain ⟨hg,hn',he⟩ := hprev b hb
      refine ⟨R b,R d,hR b,?_,fun i => (hxcell b i).symm,?_⟩
      · rw [hg,hn',he]
        exact hR d
      · intro i
        rw [if_neg hb]
        exact (hxcell d i).symm
  have hchi (i : Fin M) : |w i-1| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [(hw i).1],by linarith only [(hw i).2]⟩
  have hcell' (b : Fin M × Fin (v+1)) :
      |∑ i, (w i-1)*(powerBand p b.1.val (x b.2.val b.1.val i)-
        powerBand p b.1.val (if b.2.val = 0 then 0 else x (b.2.val-1) b.1.val i))| ≤
        (A0*Real.sqrt H)*(scalarDyadicResolution b.2.val)^(-a)*
          ((scalarDyadicHeight b.1.val)^(p/2-1-a)*Real.sqrt
            (∑ i ∈ univ.filter (fun i => scalarDyadicHeight b.1.val/4 ≤ |z i| ∧
              |z i| ≤ 3*scalarDyadicHeight b.1.val), |z i|^p)) := by
    obtain ⟨U,V,hU,hV,hx,hy⟩ := hrecords b
    have hbq : b.2.val ≤ v := Nat.lt_succ_iff.mp b.2.isLt
    have hx' (i : Fin M) : |(∑ r ∈ U, r.1 i)-z i| ≤ tau b*t b := by
      rw [hx i]
      exact happrox b.2.val hbq b.1.val b.1.isLt i
    have hy0 (hb : b.2.val = 0) (i : Fin M) : (∑ r ∈ V, r.1 i) = 0 := by
      rw [hy i,if_pos hb]
    have hy' (hb : b.2.val ≠ 0) (i : Fin M) :
        |(∑ r ∈ V, r.1 i)-z i| ≤ 2*tau b*t b := by
      rw [hy i,if_neg hb]
      change _ ≤ 2*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
      rw [← pgm_previous_resolution b.2.val hb]
      exact happrox (b.2.val-1) (by omega) b.1.val b.1.isLt i
    have hd := hcell b z U V hU hV hx' hy0 hy'
    change |∑ i, (w i-1)*(powerBand p b.1.val (∑ r ∈ U, r.1 i)-
      powerBand p b.1.val (∑ r ∈ V, r.1 i))| ≤
        Real.sqrt (256*(n:ℝ)*(2*C0)*H*pgm_bandEnergyConstant p)*c^(-1-a)*
        (scalarDyadicResolution b.2.val)^(-a)*(scalarDyadicHeight b.1.val)^(p/2-1-a)*
        Real.sqrt (∑ i ∈ univ.filter (fun i => scalarDyadicHeight b.1.val/4 ≤ |z i| ∧
          |z i| ≤ 3*scalarDyadicHeight b.1.val), |z i|^p) at hd
    rw [hcoef] at hd
    simpa only [hx,hy,mul_assoc] using hd
  refine hv (fun i => w i-1) z x hchi hz hFz
    (fun j hj i => happrox v le_rfl j (mem_range.mp hj) i) ?_ ?_
  · intro j hj
    let b : Fin M × Fin (v+1) := (⟨j,mem_range.mp hj⟩,⟨0,Nat.zero_lt_succ v⟩)
    have hd := hcell' b
    change |∑ i, (w i-1)*(powerBand p j (x 0 j i)-powerBand p j 0)| ≤ _ at hd
    rw [pgm_power_band_zero p (zero_lt_one.trans hp) j] at hd
    simpa only [sub_zero] using hd
  · intro q hq' j hj
    let b : Fin M × Fin (v+1) := (⟨j,mem_range.mp hj⟩,⟨q+1,by omega⟩)
    have hd := hcell' b
    simpa only [b,Nat.succ_ne_zero,if_false,Nat.succ_sub_one] using hd

#print axioms pgm_bounded_test_family

/-- Restricting a test to the retained set cannot increase its moment. -/
theorem pgm_retained_moment_le {M : ℕ} (S : Finset (Fin M)) (z : Fin M → ℝ)
    (p : ℝ) (hp : 0 < p) :
    (∑ i, |if i ∈ S then z i else 0|^p) ≤ ∑ i, |z i|^p := by
  classical
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · rw [if_pos hi]
  · rw [if_neg hi, abs_zero, Real.zero_rpow hp.ne']
    exact Real.rpow_nonneg (abs_nonneg _) _

/-- Coordinates where the coloring is fixed contribute no error. -/
theorem pgm_retained_discrepancy_eq {M : ℕ} (S : Finset (Fin M)) (z w : Fin M → ℝ)
    (p : ℝ) (hw : ∀ i ∉ S, w i = 1) :
    (∑ i, (w i-1)*|if i ∈ S then z i else 0|^p) =
      ∑ i, (w i-1)*|z i|^p := by
  classical
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [if_pos hi]
  · simp only [hw i hi, sub_self, zero_mul]

/-- The concrete refined column dictionary supplies exactly the mass,
nonzero-profile, realization and envelope conditions of the grid. -/
theorem pgm_refined_columns_cell {M n : ℕ}
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (u h p W : ℝ) (N D : Fin n → ℕ)
    (hh : 0 < h) (hp : 0 < p)
    (hL : ∀ j, (L j).Valid u (D j:ℝ)) (hS : ∀ j, S ⊆ (L j).labels)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) :
    let e := h/2^(n+1)
    let B := W / ((e/2)^p)
    let F := variableRootedDictionary (columnStageDictionary L S hn)
      (fun k => (2:ℝ)^k*e) (∑ j, N j) (reverseMergeCap hn N D B) (reverseActive n) n
    let X := rootedLayerWeight (refinedColumnWeight hn u B N D) n
    (∀ i, ∑ r ∈ F i, Real.exp (-pgm_profileCost X r.2) ≤ 1) ∧
    (∀ i, ∀ r ∈ F i, r.2 ≠ 0) ∧
    ∀ (c : Fin n → ColumnList M) (z : Fin M → ℝ),
      (∀ j, (c j).Valid (L j) (N j:ℝ)) →
      (∑ i, |z i|^p) ≤ W →
      (∀ i ∈ S, |z i-∑ j : Fin n, (c j).eval (L j) i| ≤ e/2) →
      ∃ U, pgm_realizedInput F N ⌈B⌉₊ U ∧
        ∀ i, |(∑ r ∈ U, r.1 i)-(if i ∈ S then z i else 0)| ≤ h := by
  classical
  intro e B F X
  refine ⟨?_,?_,?_⟩
  · intro i
    exact refined_column_dictionary_mass L S hn u e B N D hL hS hD i
  · intro i r hr
    exact (variable_dictionary_profile _ _ _ _ _ _ _ _ hr).1
  · intro c z hc hm he
    have hm' := (pgm_retained_moment_le S z p hp).trans hm
    obtain ⟨U,_,hd,ha,hp',hn',hr,ht⟩ :=
      refined_records_from_columns L c S z u h p W N D hn hh hp hL hS hc hm' he
    exact ⟨U,⟨hn',hd,hr,hp',ht⟩,fun i => (ha i).le⟩

#print axioms pgm_retained_moment_le
#print axioms pgm_retained_discrepancy_eq
#print axioms pgm_refined_columns_cell

end PTPairedGrid

