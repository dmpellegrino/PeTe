import RosWeightedGeomSharpStep
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem geomSharp_base (r R : ℝ) (hr : 2<r) (n : ℕ) (hn : 0<n)
    (hR : (n:ℝ)^(2/r)≤R) :
    1≤R ∧ (n:ℝ)≤R^(r/2) := by
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hr0 : 0<r := by linarith
  have h1 : 1≤(n:ℝ)^(2/r) := Real.one_le_rpow hn1 (by positivity)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hR (by positivity : 0≤r/2)
  rw [← Real.rpow_mul (Nat.cast_nonneg n),show 2/r*(r/2)=1 by field_simp,Real.rpow_one] at hh
  exact ⟨h1.trans hR,hh⟩

theorem geomSharp_ceiling (R : ℝ) (hR : 1≤R) (n : ℕ) (hRn : R≤n) :
    R≤(⌈R⌉₊:ℝ) ∧ (⌈R⌉₊:ℝ)≤2*R ∧ ⌈R⌉₊≤n := by
  refine ⟨Nat.le_ceil _,?_,Nat.ceil_le.mpr hRn⟩
  linarith [Nat.ceil_lt_add_one (show 0≤R by linarith)]

/-- The lower extreme is represented by ceil(R) unit weights. -/
theorem geomSharp_low (p : ℝ≥0∞) [Fact (1≤p)] (hp : 2<p.toReal) (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : (n:ℝ)^(2/p.toReal)≤R) (hRn : R≤n) :
    ∃ w : Fin n→ℝ,
      (∀ i, 0≤w i) ∧ (∀ i, w i≤1) ∧ Antitone w ∧
      R≤∑ i, (w i)^2 ∧ (∑ i, (w i)^2)≤2*R ∧
      R^(p.toReal/2) ≤ (2:ℝ)^(p.toReal-1)*F p w 1 ∧
      F p w 1≤(1+(2:ℝ)^(p.toReal/2))*R^(p.toReal/2) := by
  let r := p.toReal
  have hr : 2<r := hp
  obtain ⟨hR1,hnR⟩ := geomSharp_base r R hr n hn hR
  let l := ⌈R⌉₊
  obtain ⟨hRl,hlR,hln⟩ := geomSharp_ceiling R hR1 n hRn
  let w := geomStep n l 1
  have hl1 : (1:ℝ)≤l := hR1.trans hRl
  have hmass : (∑ i, (w i)^2)=(l:ℝ) := by simp [w,geomStep_mass n l hln 1]
  refine ⟨w,geomStep_nonneg n l 1 (by norm_num),geomStep_le_one n l 1 (by norm_num),
    geomStep_antitone n l 1 (by norm_num),by rw [hmass]; exact hRl,by rw [hmass]; exact hlR,?_ ,?_⟩
  · have hh := geomStep_F_lower p hp hln 1 1 (by norm_num) (by norm_num)
    simp only [Real.one_rpow,div_one,mul_one] at hh
    have hpow : (l:ℝ)^(r/2)≤(l:ℝ)^(r-1) := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
    change (l:ℝ)+min ((l:ℝ)^(r/2)) ((l:ℝ)^(r-1)) ≤ (2:ℝ)^(r-1)*F p w 1 at hh
    rw [min_eq_left hpow] at hh
    exact (Real.rpow_le_rpow (by linarith : 0≤R) hRl (by linarith : 0≤r/2)).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg l)).trans hh)
  · have hh := F_step_upper p hp l hln 1 1
    simp only [Real.one_rpow,div_one] at hh
    have he := Real.rpow_le_rpow (Nat.cast_nonneg l) hlR (show 0≤r/2 by linarith)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith : 0≤R)] at he
    exact hh.trans (by nlinarith)

/-- The truncated support at the upper extreme remains between R and
2*R^(2p/(p+2)), and is at least min(n,R^(2p/(p+2))). -/
theorem geomSharp_support (r R : ℝ) (hr : 2<r) (hR : 1≤R) (n : ℕ) (hRn : R≤n) :
    let b := 2*r/(r+2)
    let l := min n ⌈R^b⌉₊
    R≤(l:ℝ) ∧ (l:ℝ)≤2*R^b ∧ min (n:ℝ) (R^b)≤l ∧ l≤n := by
  dsimp only
  let b := 2*r/(r+2)
  have hb : 1≤b := (le_div_iff₀ (by linarith : 0<r+2)).mpr (by linarith)
  have hRb : 1≤R^b := Real.one_le_rpow hR (by linarith)
  have hRpow : R≤R^b := by
    calc
      _ = R^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR hb
  have hceil := Nat.le_ceil (R^b)
  have hceil2 : (⌈R^b⌉₊:ℝ)≤2*R^b := by linarith [Nat.ceil_lt_add_one (show 0≤R^b by linarith)]
  have hcast : (↑(min n ⌈R^b⌉₊):ℝ)=min (n:ℝ) (⌈R^b⌉₊:ℝ) := Nat.cast_min _ _
  change R≤((min n ⌈R^b⌉₊:ℕ):ℝ) ∧ ((min n ⌈R^b⌉₊:ℕ):ℝ)≤2*R^b ∧
    min (n:ℝ) (R^b)≤((min n ⌈R^b⌉₊:ℕ):ℝ) ∧ min n ⌈R^b⌉₊≤n
  rw [hcast]
  exact ⟨le_min hRn (hRpow.trans hceil),(min_le_right _ _).trans hceil2,min_le_min le_rfl hceil,min_le_left _ _⟩

#print axioms geomSharp_low
#print axioms geomSharp_support
end
end RosWeighted
