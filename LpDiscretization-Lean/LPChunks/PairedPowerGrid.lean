import LPChunks.PairedChargeScale
import LPChunks.PairedEnergyScale

open scoped BigOperators

namespace PTPairedGrid
open Finset PTGraphs PTPaired.BandSum

set_option maxHeartbeats 500000

/-- One constant for the first band approximation and for all
subsequent differences. In particular the first approximation does
not need a spurious estimate of the distance to the zero vector. -/
noncomputable def pgm_bandEnergyConstant (p : ℝ) : ℝ :=
  9*(2*(⌈p⌉₊:ℝ))^2*(4:ℝ)^p +
    (256:ℝ)^2*(4:ℝ)^p*((2:ℝ)^p)^2

theorem pgm_power_band_zero (p : ℝ) (hp : 0 < p) (j : ℕ) :
    powerBand p j 0 = 0 := by
  by_contra h
  have hb := (power_band_support p j hp 0 h).1
  have ht : 0 < scalarDyadicHeight j := by
    unfold scalarDyadicHeight
    positivity
  rw [abs_zero] at hb
  linarith only [hb,ht]

/-- Derive the actual squared energy of the scalar difference at a
grid cell from its two approximation errors. At q=0 the second
vector is zero, and the initial amplitude estimate is used instead. -/
theorem pgm_power_cell_energy {M : ℕ}
    (p : ℝ) (hp : 1 < p) (j q : ℕ) (z x y : Fin M → ℝ)
    (hx : ∀ i, |x i-z i| ≤ scalarDyadicResolution q*scalarDyadicHeight j)
    (hy0 : q = 0 → ∀ i, y i = 0)
    (hy : q ≠ 0 → ∀ i, |y i-z i| ≤ 2*scalarDyadicResolution q*scalarDyadicHeight j) :
    let t := scalarDyadicHeight j
    let tau := scalarDyadicResolution q
    let F := ∑ i ∈ univ.filter (fun i => t/4 ≤ |z i| ∧ |z i| ≤ 3*t), |z i|^p
    (∑ i, (powerBand p j (x i)-powerBand p j (y i))^2) ≤
      pgm_bandEnergyConstant p*F*tau^2*(t^(p/2))^2 := by
  classical
  intro t tau F
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ht : 0 < t := by dsimp [t,scalarDyadicHeight]; positivity
  have htau : 0 < tau := by dsimp [tau,scalarDyadicResolution]; positivity
  have htau1 : tau ≤ (1:ℝ)/256 := by
    dsimp [tau,scalarDyadicResolution]
    apply one_div_le_one_div_of_le (by norm_num)
    have h : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
    nlinarith only [h]
  have hsmall : 2*tau*t ≤ t/4 := by
    have h := mul_le_mul_of_nonneg_right htau1 ht.le
    linarith only [h,ht]
  have hx' (i : Fin M) : |x i-z i| ≤ t/4 := by
    have h := mul_le_mul_of_nonneg_right htau1 ht.le
    have hi := hx i
    change |x i-z i| ≤ tau*t at hi
    linarith only [hi,h,ht]
  have hF : 0 ≤ F := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hmono {U : ℝ} (hU : U ≤ pgm_bandEnergyConstant p) :
      U*F*tau^2*(t^(p/2))^2 ≤
        pgm_bandEnergyConstant p*F*tau^2*(t^(p/2))^2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU hF)
        (sq_nonneg tau)) (sq_nonneg (t^(p/2)))
  by_cases hq : q = 0
  · have hzero (i : Fin M) : powerBand p j (y i) = 0 := by
      rw [hy0 hq i,pgm_power_band_zero p hp0]
    have htau0 : tau = (1:ℝ)/256 := by
      simp [tau,scalarDyadicResolution,hq]
    have he := PTPaired.initial_scaled_localized_energy ({()} : Finset Unit)
      (fun _ i => powerBand p j (x i)) z x (powerBand p j) p t hp0 ht hx'
      (fun r hr => power_band_support p j hp0 r hr) (power_band_amplitude p j hp0)
      (fun r _ s _ _ _ _ => Subsingleton.elim r s) (by intro i; simp)
    have he' : (∑ i, (powerBand p j (x i))^2) ≤
        (256:ℝ)^2*(4:ℝ)^p*((2:ℝ)^p)^2*F*tau^2*(t^(p/2))^2 := by
      rw [htau0]
      simpa only [Finset.sum_singleton] using he
    simp only [hzero,sub_zero]
    refine he'.trans (hmono ?_)
    unfold pgm_bandEnergyConstant
    exact le_add_of_nonneg_left (by positivity)
  · have he := PTPaired.paired_scaled_localized_energy ({()} : Finset Unit)
      (fun _ i => powerBand p j (x i)-powerBand p j (y i))
      z x y (powerBand p j) p t tau ((2*(⌈p⌉₊:ℝ))*t^(p-1)) (2*(⌈p⌉₊:ℝ))
      hp0 ht htau.le (by positivity) (by positivity) hsmall hx (hy hq)
      (fun r hr => power_band_support p j hp0 r hr) (power_band_lipschitz p hp j)
      le_rfl (fun r _ s _ _ _ _ => Subsingleton.elim r s) (by intro i; simp)
    have he' : (∑ i, (powerBand p j (x i)-powerBand p j (y i))^2) ≤
        9*(2*(⌈p⌉₊:ℝ))^2*(4:ℝ)^p*F*tau^2*(t^(p/2))^2 := by
      simpa only [Finset.sum_singleton] using he
    refine he'.trans (hmono ?_)
    unfold pgm_bandEnergyConstant
    exact le_add_of_nonneg_right (by positivity)

/-- Apply the certified common coloring to the actual power bands.
The dictionary hypotheses are independent of the test z. All scalar
energy bounds, including the initial cell, are consequences of the
approximation errors, not additional assumptions on realized records. -/
theorem pgm_common_power_band_scaled {C : Type*} [Fintype C] {M : ℕ}
    (l v : ℕ) (a c p C0 H : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hp : 1 < p)
    (hC : 0 ≤ C0) (hH : 1 ≤ H)
    (F G : Fin l × Fin v → Fin M →
      Finset (ProfiledRecord (Fin M) (Fin ⌈1/a⌉₊)))
    (X Y : Fin l × Fin v → Fin ⌈1/a⌉₊ → ℝ)
    (D E : Fin l × Fin v → ℕ) (wmesh : Fin l × Fin v → ℝ)
    (S : Finset (Fin M)) (cost : C → Fin M → ℝ) :
    let n := ⌈1/a⌉₊
    let t := fun b : Fin l × Fin v => scalarDyadicHeight b.1.val
    let tau := fun b : Fin l × Fin v => scalarDyadicResolution b.2.val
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
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ d, (∑ i, w i*cost d i) = ∑ i, cost d i) ∧
      (∀ i ∉ S, w i = 1) ∧
      ∀ b (z : Fin M → ℝ) A B,
        pgm_realizedInput (F b) (N b) (D b) A →
        pgm_realizedInput (G b) (P b) (E b) B →
        let x := fun i => ∑ r ∈ A, r.1 i
        let y := fun i => ∑ r ∈ B, r.1 i
        (∀ i, |x i-z i| ≤ tau b*t b) →
        (b.2.val = 0 → ∀ i, y i = 0) →
        (b.2.val ≠ 0 → ∀ i, |y i-z i| ≤ 2*tau b*t b) →
        let g := fun i => powerBand p b.1.val (x i)-powerBand p b.1.val (y i)
        let Fb := ∑ i ∈ univ.filter
          (fun i => t b/4 ≤ |z i| ∧ |z i| ≤ 3*t b), |z i|^p
        |∑ i, (w i-1)*g i| ≤
          Real.sqrt (256*(n:ℝ)*(2*C0)*H*pgm_bandEnergyConstant p)*
          c^(-1-a)*(tau b)^(-a)*(t b)^(p/2-1-a)*Real.sqrt Fb := by
  classical
  intro n t tau mesh N P K Q major hu1 huw hF hG hnF hnG hX hY hmerge hq hcost hmask
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos (show (0:ℝ) < 1 by norm_num) ha)
  obtain ⟨w,hw,hs,hu,hm,hcell⟩ :=
    pgm_realized_grid_discrepancy l v hn F G (fun b => powerBand p b.1.val)
      (fun b => pgm_power_band_zero p (zero_lt_one.trans hp) b.1.val)
      N P D E X Y S cost hF hG hnF hnG hcost hmask
  refine ⟨w,hw,hs,hu,hm,?_⟩
  intro b z A B hA hB x y hx hy0 hy g Fb
  have ht : 0 < t b := by dsimp [t,scalarDyadicHeight]; positivity
  have htau : 0 < tau b := by dsimp [tau,scalarDyadicResolution]; positivity
  have hB0 : 0 ≤ pgm_bandEnergyConstant p := by
    unfold pgm_bandEnergyConstant
    positivity
  have hFb : 0 ≤ Fb := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hEn : 0 ≤ ∑ i, (g i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  have he : (∑ i, (g i)^2) ≤
      pgm_bandEnergyConstant p*Fb*(tau b)^2*((t b)^(p/2))^2 :=
    pgm_power_cell_energy p hp b.1.val b.2.val z x y hx hy0 hy
  have hd := hcell b A B hA hB
  exact pgm_scaled_cell_discrepancy a c (tau b) (t b) p (wmesh b) C0 H
    (pgm_gridDiscard n b) (pgm_bandEnergyConstant p) Fb
    (∑ i, (g i)^2) (∑ i, (w i-1)*g i) (X b) (Y b) (K b) (Q b)
    ha hc htau ht (hu1 b) (huw b) hC hH hB0 hFb hEn
    (hX b) (hY b) (hmerge b) (hq b) he hd

#print axioms pgm_power_band_zero
#print axioms pgm_power_cell_energy
#print axioms pgm_common_power_band_scaled

end PTPairedGrid

