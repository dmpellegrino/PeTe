import Applications
import Evaluation
import MeasureBound
import LargeNumbers
import Comparison

namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Filter Topology
open Moments Radial Torus
noncomputable section
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)}
lemma evaluationBound {ε : ℝ} (he : 0 < ε) (hm : 0 < m) (hn : 0 < Λ.card)
    (a : Coeff Λ) (ha : ε < ratio m (coeffs a)) (hr : energy (coeffs a) ≤ 2*Λ.card)
    (z : T n) : evaluation Λ z a ≤ 2*√((Λ.card:ℝ)^(1/(m:ℝ)))/ε := by
  let v : Fin n → Disc := fun j => ⟨z j, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Circle.norm_coe _).le⟩
  have c : Continuous (discPoly Λ (coeffs a)) := by unfold discPoly; fun_prop
  let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hb : ‖poly Λ (coeffs a) z‖ ≤ supDisc Λ (coeffs a) :=
    le_ciSup (isCompact_range c.norm).bddAbove v
  have hn' : 0 < (Λ.card:ℝ) := by exact_mod_cast hn
  have ht := levelSet hm he (coeffs a) ha hr
  unfold evaluation
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hb) (sqrt_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2/(Λ.card:ℝ))).trans_eq ?_
  field_simp

/-- The Gaussian maximum comparison needed only on the selected points. -/
def gridComparison (Λ : Finset (Fin n → ℕ)) (m : ℕ) (L : ℝ) : Prop :=
  ∀ z : Fin ⌈exp L⌉₊ → T n,
    (∀ i j, i ≠ j → ‖Q Λ (z i / z j)‖ ≤ ((4:ℝ)^m)⁻¹ * Λ.card) →
    ∀ h : ℝ, h ≤ 127/100 * √L →
    (gaussian (Coeff Λ)).real {a | (⨆ i, evaluation Λ (z i) a) ≤ h} ≤
      exp (-(L / (3200*((4:ℝ)^m)⁻¹))) + exp (-exp (3*L/20))

theorem largeReduction [Nonempty ↥Λ] (hm : 460 ≤ m) {ε : ℝ} (he : 0 < ε)
    (hs : 10240000 / (16129*ε^2*log 4) ≤ (m:ℝ))
    (hd : ∀ a : ↥Λ, ∑ j, a.val j = m) :
    let D := (Λ.card:ℝ)^(1/(m:ℝ))
    let L := (m:ℝ)*log 4*D/256
    1710 ≤ D → gridComparison Λ m L →
    (gaussian (Coeff Λ)).real {a | ε < ratio m (coeffs a)} ≤
      4 * exp (-(D/1710 * (4:ℝ)^m)) := by
  intro D L hD hg
  have hp : 0 < m := by omega
  have hn : Λ.Nonempty := by obtain ⟨a⟩ := ‹Nonempty ↥Λ›; exact ⟨_,a.property⟩
  have h3 : 3 ≤ Λ.card := by
    have hu : D ≤ (Λ.card:ℝ) := by
      have h1 : (1:ℝ) ≤ Λ.card := by exact_mod_cast Finset.card_pos.mpr hn
      have h2 : (1:ℝ) ≤ m := by exact_mod_cast hp
      exact Real.rpow_le_self_of_one_le h1 ((div_le_one (by positivity)).mpr h2)
    exact_mod_cast (show (3:ℝ) ≤ Λ.card by linarith)
  obtain ⟨z,hz⟩ := lemma35 hd hp hn (D := D) rfl (by linarith)
  obtain ⟨_,_,hh⟩ := largeLevel hm hD he hs (L := L) rfl
  have comp := hg z hz _ hh
  let ν := gaussian (Coeff Λ)
  let A := {a : Coeff Λ | ε < ratio m (coeffs a)}
  let H := {a : Coeff Λ | energy (coeffs a) ≤ 2*Λ.card}
  have eq : ν.real (A ∩ H) = ν.real A * ν.real H :=
    (congrArg ENNReal.toReal (ratio_energy_event (Λ := Λ) hp ε (2*Λ.card))).trans
      ENNReal.toReal_mul
  have half : 1/2 ≤ ν.real H := radiusHalf h3
  have sub : A ∩ H ⊆ {a | (⨆ i, evaluation Λ (z i) a) ≤ 2*√D/ε} := by
    intro a ha
    let _ : Nonempty (Fin ⌈exp L⌉₊) := Fin.pos_iff_nonempty.mp (Nat.ceil_pos.mpr (exp_pos L))
    exact ciSup_le (fun i => evaluationBound he hp (by omega) a ha.1 ha.2 (z i))
  have est := (measureReal_mono (μ := ν) sub).trans comp
  rw [eq] at est
  apply largeConclusion hm hD (L := L) rfl
  change ν.real A ≤ _
  linarith only [est, mul_le_mul_of_nonneg_left half (measureReal_nonneg (μ := ν) (s := A))]

theorem gridFromLaws [Nonempty ↥Λ] {L : ℝ} (hL : 1000 ≤ L)
    (hδ : ((4:ℝ)^m)⁻¹ ≤ 1/1024)
    (joint : ∀ z : Fin ⌈exp L⌉₊ → T n, HasGaussianLaw
      (fun a i => evaluation Λ (z i) a) (gaussian (Coeff Λ)))
    (mean : ∀ z, ∫ a, evaluation Λ z a ∂gaussian (Coeff Λ) = 0)
    (variance : ∀ z, ∫ a, evaluation Λ z a ^ 2 ∂gaussian (Coeff Λ) = 1)
    (cov : ∀ z w, (∫ a, evaluation Λ z a * evaluation Λ w a ∂gaussian (Coeff Λ)) =
      (Q Λ (z / w)).re / Λ.card)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : Option (Fin ⌈exp L⌉₊) → Ω → ℝ)
    (hZ : HasGaussianLaw (fun w i => Z i w) ν)
    (mz : ∀ i, Measurable (Z i))
    (z0 : ∀ i, ∫ w, Z i w ∂ν = 0)
    (z2 : ∀ i j, (∫ w, Z i w * Z j w ∂ν) = if i = j then 1 else 0)
    (hch : ∀ t : ℝ, 0 < t → ν.real {w | Z none w ≤ -t} ≤ exp (-(t^2)/2))
    {q : ℝ} (hq : q ≤ 1)
    (hprod : ν.real {w | ∀ i, Z (some i) w ≤ 13/10 * √L} = (1-q)^⌈exp L⌉₊)
    (hm : let x := 13/10 * √L
          x / (1 + x^2) * ((√(2*π))⁻¹ * exp (-(x^2)/2)) ≤ q) :
    gridComparison Λ m L := by
  intro z hz h hh
  have mx (i : Fin ⌈exp L⌉₊) : Measurable (evaluation Λ (z i)) := by
    apply Continuous.measurable
    unfold evaluation poly coeffs
    fun_prop
  have hn : 0 < (Λ.card:ℝ) := by
    rw [← Fintype.card_coe]; positivity
  refine compare36 (fun i => evaluation Λ (z i)) Z (joint z) hZ mx mz
    (fun i => mean _) z0 (fun i => variance _) z2 hL (Nat.le_ceil _)
    (by positivity) hδ hh ?_ hch hq hprod hm
  intro i j hij
  rw [cov, div_le_iff₀ hn]
  exact (Complex.re_le_norm _).trans (hz i j hij)
#print axioms evaluationBound
#print axioms largeReduction
#print axioms gridFromLaws

theorem theoremBFromComparison {d : ℕ → ℕ} (S : ∀ j, Finset (Fin (d j) → ℕ))
    [∀ j, Nonempty ↥(S j)] (hd : ∀ j, ∀ a : ↥(S j), ∑ i, a.val i = j)
    (hc : ∀ᶠ m in atTop, let D := ((S m).card:ℝ)^(1/(m:ℝ))
      1710 ≤ D → gridComparison (S m) m ((m:ℝ)*log 4*D/256)) :
    Tendsto (fun j => (S j).card) atTop atTop ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun j => sphereTail (S j) j ε) atTop (𝓝 0) := by
  apply theoremBFromLarge
  intro ε he
  have hb : ∀ᶠ m : ℕ in atTop, 10240000 / (16129 * ε^2 * log 4) ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hc,hb,eventually_ge_atTop 460] with m hh hs hm
  intro D hD
  exact largeReduction hm he hs (hd m) hD (hh hD)
#print axioms theoremBFromComparison
end
end TypicalBH

