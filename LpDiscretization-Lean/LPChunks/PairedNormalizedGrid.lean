import LPChunks.PairedPowerGrid

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs PTPaired.BandSum

set_option maxHeartbeats 800000

theorem pgm_previous_resolution (q : ℕ) (hq : q ≠ 0) :
    scalarDyadicResolution (q-1) = 2*scalarDyadicResolution q := by
  cases q with
  | zero => exact False.elim (hq rfl)
  | succ q =>
    rw [Nat.succ_sub_one]
    unfold scalarDyadicResolution
    rw [pow_succ]
    field_simp [pow_ne_zero q (by norm_num : (2:ℝ) ≠ 0)]; ring

/-- Section 5, (5.5): choose the finest mesh from W before choosing
the universal dictionaries and the coloring. The only remaining
geometric input is the coherent realization of each normalized test
in the fixed dictionaries, with the specified charges and caps.
The terminal band error and finite height tail are derived, not assumed. -/
theorem pgm_normalized_power_grid {C : Type*} [Fintype C] {M : ℕ}
    (a c p sigma W C0 : ℝ)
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
      (∀ z : Fin M → ℝ, (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) = W →
        ∃ x : ℕ → ℕ → Fin M → ℝ,
          (∀ q ≤ v, ∀ j < M, ∀ i,
            |x q j i-z i| ≤ scalarDyadicResolution q*scalarDyadicHeight j) ∧
          ∀ b, ∃ U V,
            pgm_realizedInput (F b) (N b) (D b) U ∧
            pgm_realizedInput (G b) (P b) (E b) V ∧
            (∀ i, (∑ r ∈ U, r.1 i) = x b.2.val b.1.val i) ∧
            (∀ i, (∑ r ∈ V, r.1 i) =
              if b.2.val = 0 then 0 else x (b.2.val-1) b.1.val i)) →
      ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
        4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
        (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
        (∀ i ∉ S, w i = 1) ∧
        ∀ z : Fin M → ℝ, (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) = W →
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
  obtain ⟨v,hv⟩ := normalized_moment_grid_bound (I := Fin M)
    p a sigma W A0 ha hk hs hW hA0
  simp only [Fintype.card_fin] at hv
  refine ⟨v,?_⟩
  intro F G X Y D E wmesh S cost t tau mesh N P K Q major
    hu1 huw hF hG hnF hnG hX hY hmerge hq hcost hmask hreal
  obtain ⟨w,hw,hwcard,hwcost,hwS,hcell⟩ :=
    pgm_common_power_band_scaled M (v+1) a c p C0 H ha hc hp hC0 hH
      F G X Y D E wmesh S cost hu1 huw hF hG hnF hnG hX hY hmerge hq hcost hmask
  refine ⟨w,hw,hwcard,hwcost,hwS,?_⟩
  intro z hz hFz
  obtain ⟨x,happrox,hrecords⟩ := hreal z hz hFz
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

#print axioms pgm_previous_resolution
#print axioms pgm_normalized_power_grid

/-- Cellwise realizations on the prescribed test family suffice.
The same chosen records serve as the previous list at the next resolution. -/
theorem pgm_normalized_test_family {C : Type*} [Fintype C] {M : ℕ}
    (test : (Fin M → ℝ) → Prop) (a c p sigma W C0 : ℝ)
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
      (∀ z : Fin M → ℝ, test z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) = W →
        ∀ b, ∃ U, pgm_realizedInput (F b) (N b) (D b) U ∧
          ∀ i, |(∑ r ∈ U, r.1 i)-z i| ≤ tau b*t b) →
      ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
        4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
        (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
        (∀ i ∉ S, w i = 1) ∧
        ∀ z : Fin M → ℝ, test z → (∀ i, |z i| ≤ 1) → (∑ i, |z i|^p) = W →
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
  obtain ⟨v,hv⟩ := normalized_moment_grid_bound (I := Fin M)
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

#print axioms pgm_normalized_test_family

end PTPairedGrid

