import LPChunks.PairedRefinedGridBridge
import LPChunks.RootedEntropyScale

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs PTHeight PTPaired.BandSum

set_option maxHeartbeats 800000

/-- Apply the bounded-moment grid theorem to the actual column layers.
Only the numerical degree/charge estimates and existence of valid
lists approximating each test on S are required. -/
theorem pgm_concrete_column_grid {C : Type*} [Fintype C] {M : ℕ}
    (test : Finset (Fin M) → (Fin M → ℝ) → Prop)
    (a c p sigma W C0 : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < p/2-1-a)
    (hs : 2*a < sigma) (hW : 1 ≤ W) (hC0 : 0 ≤ C0) :
    let n := ⌈1/a⌉₊
    let hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
    let H := 1+Real.log (2+W)
    let A0 := Real.sqrt (256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)*c^(-1-a)
    let beta := 1/(2+sigma)
    let delta := 1-2*beta*(1+a)
    let X0 := (2:ℝ)^a
    let rho := (2:ℝ)^(-(p/2-1-a))
    let T := A0*(X0/(X0-1))*Real.sqrt (4/(1-rho^2))
    let J := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
    ∃ v : ℕ, ∀
      (L : Fin M × Fin (v+1) → Fin n → ColumnLayer M)
      (Dcol : Fin M × Fin (v+1) → Fin n → ℕ)
      (S : Finset (Fin M)) (cost : C → Fin M → ℝ),
      let t := fun b : Fin M × Fin (v+1) => scalarDyadicHeight b.1.val
      let tau := fun b : Fin M × Fin (v+1) => scalarDyadicResolution b.2.val
      let h := fun b => tau b*t b
      let mesh := fun b => c*tau b*t b
      let prev := fun b : Fin M × Fin (v+1) => (b.1, (⟨b.2.val-1,by omega⟩ : Fin (v+1)))
      let N := fun b (j : Fin n) => ⌈(mesh b^(a*(j.val:ℝ)))^2/(mesh b)^2⌉₊
      let B := fun b => W / (((h b/2^(n+1))/2)^p)
      let cap := fun b => ⌈B b⌉₊
      let X := fun b => rootedLayerWeight (refinedColumnWeight hn (mesh b) (B b) (N b) (Dcol b)) n
      let Y := fun b => if b.2.val = 0 then (fun _ : Fin n => 0) else X (prev b)
      let E := fun b => if b.2.val = 0 then 0 else cap (prev b)
      let K := fun b => ∑ j, (N b j+N (prev b) j)
      let Q := fun b => cap b+E b
      let major := fun b (j : Fin n) =>
        C0*((mesh b)^(-a))^(j.val+1)*(H+(mesh b)^(-a))
      (∀ b, mesh b ≤ 1) →
      (∀ b j, (L b j).Valid (mesh b) (Dcol b j:ℝ)) →
      (∀ b j, S ⊆ (L b j).labels) →
      (∀ b i j, i.val ≤ j.val → Dcol b i ≤ Dcol b j) →
      (∀ b j, X b j ≤ major b j) →
      (∀ b j, Y b j ≤ major b j) →
      (∀ b j, Real.log 2+Real.log ((K b:ℝ)+1)+Real.log ((Q b:ℝ)+1) ≤ major b j) →
      (∀ b j, -Real.log (pgm_gridDiscard n b) ≤ major b j) →
      ((Fintype.card C:ℝ) ≤ (M:ℝ)/128) →
      (((univ \ S).card:ℝ) ≤ (M:ℝ)/128) →
      (∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
        ∀ b, ∃ lists : Fin n → ColumnList M,
          (∀ j, (lists j).Valid (L b j) (N b j:ℝ)) ∧
          (∀ i ∈ S, |z i-∑ j : Fin n, (lists j).eval (L b j) i| ≤ (h b/2^(n+1))/2)) →
      ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
        4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
        (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
        (∀ i ∉ S, w i = 1) ∧
        ∀ z : Fin M → ℝ, test S z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) ≤ W →
          |∑ i, (w i-1)*|z i|^p|/W ≤
            (T*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J/256+1)*W^(-beta) := by
  classical
  intro n hn H A0 beta delta X0 rho T J
  have hp : 0 < p := by linarith only [ha,hk]
  let maskedTest (S : Finset (Fin M)) (z : Fin M → ℝ) :=
    ∃ y : Fin M → ℝ, test S y ∧ (∀ i, |y i| ≤ 1) ∧ (∑ i, |y i|^p) ≤ W ∧
      z = (fun i => if i ∈ S then y i else 0)
  obtain ⟨v,hv⟩ := pgm_bounded_test_family (C := C) (M := M) maskedTest
    a c p sigma W C0 ha hc hk hs hW hC0
  refine ⟨v,?_⟩
  intro L Dcol S cost t tau h mesh prev N B cap X Y E K Q major
    hm hL hS hD hX hY hmerge hq hcost hmask hreal
  let F := fun b => variableRootedDictionary (columnStageDictionary (L b) S hn)
      (fun k => (2:ℝ)^k*(h b/2^(n+1))) (∑ j, N b j)
      (reverseMergeCap hn (N b) (Dcol b) (B b)) (reverseActive n) n
  let G := fun b : Fin M × Fin (v+1) => if b.2.val = 0 then (fun _ => ∅) else F (prev b)
  have hh (b) : 0 < h b := by
    dsimp [h,tau,t,scalarDyadicResolution,scalarDyadicHeight]
    positivity
  have hcell (b : Fin M × Fin (v+1)) :
      (∀ i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (X b) r.2) ≤ 1) ∧
      (∀ i, ∀ r ∈ F b i, r.2 ≠ 0) ∧
      ∀ (lists : Fin n → ColumnList M) (z : Fin M → ℝ),
        (∀ j, (lists j).Valid (L b j) (N b j:ℝ)) →
        (∑ i, |z i|^p) ≤ W →
        (∀ i ∈ S, |z i-∑ j : Fin n, (lists j).eval (L b j) i| ≤ (h b/2^(n+1))/2) →
        ∃ U, pgm_realizedInput (F b) (N b) (cap b) U ∧
          ∀ i, |(∑ r ∈ U, r.1 i)-(if i ∈ S then z i else 0)| ≤ h b :=
    pgm_refined_columns_cell (L b) S hn (mesh b) (h b) p W (N b) (Dcol b)
      (hh b) hp (hL b) (hS b) (hD b)
  have hmesh (b : Fin M × Fin (v+1)) : mesh b ≤ mesh (prev b) := by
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
      change c*scalarDyadicResolution b.2.val*t b ≤
        c*scalarDyadicResolution (prev b).2.val*t b
      rw [hres]
      have he : 0 ≤ scalarDyadicResolution b.2.val*t b := (hh b).le
      nlinarith only [mul_nonneg hc.le he]
  have hG (b : Fin M × Fin (v+1)) (i : Fin M) :
      (∑ r ∈ G b i, Real.exp (-pgm_profileCost (Y b) r.2)) ≤ 1 := by
    by_cases hb : b.2.val = 0
    · rw [show G b = (fun _ => ∅) from if_pos hb]
      simp
    · rw [show G b = F (prev b) from if_neg hb,
        show Y b = X (prev b) from if_neg hb]
      exact (hcell (prev b)).1 i
  have hnG (b : Fin M × Fin (v+1)) (i : Fin M) (r : ProfiledRecord (Fin M) (Fin n))
      (hr : r ∈ G b i) : r.2 ≠ 0 := by
    by_cases hb : b.2.val = 0
    · rw [show G b = (fun _ => ∅) from if_pos hb] at hr
      exact False.elim (Finset.not_mem_empty _ hr)
    · rw [show G b = F (prev b) from if_neg hb] at hr
      exact (hcell (prev b)).2.1 i r hr
  have hprev (b : Fin M × Fin (v+1)) (hb : b.2.val ≠ 0) :
      G b = F (prev b) ∧ N (prev b) = N (prev b) ∧ E b = cap (prev b) := by
    exact ⟨if_neg hb,rfl,if_neg hb⟩
  have hmasked (z : Fin M → ℝ) (hz : maskedTest S z) :
      ∀ b, ∃ U, pgm_realizedInput (F b) (N b) (cap b) U ∧
        ∀ i, |(∑ r ∈ U, r.1 i)-z i| ≤ h b := by
    obtain ⟨y,hy,hya,hym,rfl⟩ := hz
    intro b
    obtain ⟨lists,hvalid,herr⟩ := hreal y hy hya hym b
    exact (hcell b).2.2 lists y hvalid hym herr
  obtain ⟨w,hw,hcard,hcost',hwS,hdisc⟩ :=
    hv F G X Y cap E (fun b => mesh (prev b)) S cost
      hm hmesh (fun b => (hcell b).1) hG
      (fun b => (hcell b).2.1) hnG hX hY hmerge hq hcost hmask hprev
      (fun z hz _ _ => hmasked z hz)
  refine ⟨w,hw,hcard,hcost',hwS,?_⟩
  intro z hz hza hzm
  let z' := fun i => if i ∈ S then z i else 0
  have hza' (i : Fin M) : |z' i| ≤ 1 := by
    by_cases hi : i ∈ S <;> simp [z',hi,hza i]
  have hzm' : (∑ i, |z' i|^p) ≤ W := (pgm_retained_moment_le S z p hp).trans hzm
  have hd := hdisc z' ⟨z,hz,hza,hzm,rfl⟩ hza' hzm'
  change |∑ i, (w i-1)*|if i ∈ S then z i else 0|^p|/W ≤ _ at hd
  rwa [pgm_retained_discrepancy_eq S z w p hwS] at hd

#print axioms pgm_concrete_column_grid

/-- The actual grid's charge at one layer in terms of its numerical
occurrence, degree, clipping-support and alphabet bounds. -/
theorem pgm_concrete_charge_bound {n : ℕ} (hn : 0 < n)
    (u B : ℝ) (hu : 0 < u) (N D : Fin n → ℕ)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (j : Fin n) :
    rootedLayerWeight (refinedColumnWeight hn u B N D) n j ≤
      (2:ℝ)^n*(Real.log 2 + 2*Real.log (((∑ t, N t : ℕ):ℝ)+1) +
        Real.log ((D j:ℝ)+1) + Real.log ((⌈B⌉₊:ℝ)+1) + Real.log (1+2/u^4)) := by
  rw [rooted_layer_weight_formula]
  exact mul_le_mul_of_nonneg_left
    (refined_column_weight_log_bound hn u B hu N D hD j) (by positivity)

#print axioms pgm_concrete_charge_bound

end PTPairedGrid

