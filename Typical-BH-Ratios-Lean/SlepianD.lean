import PairNormalD
import Comparison
import Independent
import Mills
import Evaluation
import Mills64
import Low64
namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Filter Topology Radial
open scoped RealInnerProductSpace
noncomputable section

private theorem stepD {M : ℕ} [Nonempty (Fin M)] {ι : Type} [Fintype ι]
    (v : Fin M → EuclideanSpace ℝ ι) (hv : ∀ i, ‖v i‖ = 1)
    {H δ C x y : ℝ} (hH : 0 < H) (hc : 0 < C) (hd : 0 < δ) (hd' : δ < 1)
    (ht : √δ*C+x ≤ √(1-δ)*y)
    (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ δ) :
    (gaussian (EuclideanSpace ℝ ι)).real {a | ∀ i, √2 * ⟪v i,a⟫ ≤ x*√(2*H)} ≤
      exp (-(C^2*H)) + (1-(gaussianReal 0 1).real (Set.Ioi (y*√(2*H))))^M := by
  let X := fun i a => ⟪√2 • v i,a⟫
  have hX : HasGaussianLaw (fun a i => X i a) (gaussian (EuclideanSpace ℝ ι)) :=
    gaussianId.map (ContinuousLinearMap.pi (fun i => innerSL ℝ (√2 • v i)))
  have hcov (i j : Fin M) : (∫ a, X i a * X j a ∂gaussian (EuclideanSpace ℝ ι)) =
      ⟪v i,v j⟫ := by
    unfold X
    rw [gaussianCross, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hvar (i : Fin M) : (∫ a, X i a ^ 2 ∂gaussian (EuclideanSpace ℝ ι)) = 1 := by
    simp only [sq, hcov, real_inner_self_eq_norm_sq, hv, one_mul]
  have hs := compareCommon (h := x*√(2*H)) X Independent.Z hX Independent.hZ
    (fun i => (innerSL ℝ (√2 • v i)).continuous.measurable) Independent.mz
    (fun i => projMeanD _) Independent.z0 hvar Independent.z2 hd hd'
    (fun i j h => (hcov i j).le.trans (ho i j h))
  refine le_trans (le_trans (measureReal_mono ?_) hs) ?_
  · intro a ha
    change (⨆ i, X i a) ≤ x*√(2*H)
    apply ciSup_le
    intro i
    simpa only [X, real_inner_smul_left] using ha i
  · let A := {w | Independent.Z (M := M) none w ≤ -(C*√(2*H))}
    let B := {w | ∀ i : Fin M, Independent.Z (some i) w ≤ y*√(2*H)}
    refine le_trans (measureReal_mono (s₂ := A ∪ B) (μ := Independent.ν M) ?_) ((measureReal_union_le _ _).trans ?_)
    · intro w hw
      by_cases ha : w ∈ A
      · exact Or.inl ha
      right
      intro i
      change ¬ Independent.Z none w ≤ -(C*√(2*H)) at ha
      have hi := hw i
      unfold comparator at hi
      apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos (sub_pos.mpr hd'))
      linarith only [hi, mul_le_mul_of_nonneg_right ht (sqrt_nonneg (2*H)),
        mul_le_mul_of_nonneg_left (le_of_not_ge ha) (sqrt_nonneg δ)]
    · refine add_le_add ?_ (Independent.hprod _).le
      refine (normalChernoff (Independent.mapZ none) (C*√(2*H)) (by positivity)).trans_eq ?_
      rw [mul_pow, sq_sqrt (by positivity)]
      congr 1
      ring

theorem slepianD {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] (v : Fin ⌈exp (c*n)⌉₊ → EuclideanSpace ℝ ι),
      (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → inner ℝ (v i) (v j) ≤ 4/5) →
      (gaussian (EuclideanSpace ℝ ι)).real {a | ∀ i, √2 * inner ℝ (v i) a ≤ r*√n} ≤ ε := by
  refine ⟨1/10 * √(2*c), by positivity, ?_⟩
  intro ε he
  have hH : Tendsto (fun n : ℕ => c * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hdec : Tendsto (fun H : ℝ => exp (-((1/10:ℝ)^2 * H))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<(1/10:ℝ)^2)))
  have ht : √(4/5:ℝ)*(1/10)+1/10 ≤ √(1-4/5:ℝ)*(1/2) := by
    have h1 : √(4/5:ℝ) ≤ 1 := by rw [sqrt_le_iff]; norm_num
    have h2 : (2/5:ℝ) ≤ √(1-4/5:ℝ) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  filter_upwards [hH.eventually (eventually_gt_atTop 0),
    hH.eventually (hdec.eventually (gt_mem_nhds (half_pos he))),
    hH.eventually (mills64 (x := 1/2) (ε := 1/8) (by norm_num) (by norm_num)),
    hH.eventually (low64 (y := 1/2) (η := 1/8) (by norm_num) (half_pos he))]
    with n hn hd hm hl
  intro ι inst v hv ho
  let H := c * (n:ℝ)
  let M := ⌈exp H⌉₊
  let q := (gaussianReal 0 1).real (Set.Ioi ((1/2)*√(2*H)))
  let _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (Nat.ceil_pos.mpr (exp_pos _))
  have hM : exp ((1-1/8)*H) ≤ (M:ℝ) := (exp_le_exp.mpr (by unfold H; linarith)).trans (Nat.le_ceil _)
  have hq : exp (-(((1/2:ℝ)^2+1/8)*H)) ≤ q :=
    le_trans hm (millsGaussian (by positivity))
  have hh := hl M q hM hq measureReal_le_one
  rw [show 1/10 * √(2*c) * √(n:ℝ) = 1/10 * √(2*H) by
    unfold H; rw [mul_assoc, ← sqrt_mul (by positivity), mul_assoc]]
  refine (stepD v hv hn (by norm_num) (by norm_num) (by norm_num) ht ho).trans ?_
  change exp (-((1/10:ℝ)^2 * H)) + (1-q)^M ≤ ε
  linarith [exp_pos (-H)]
#print axioms slepianD
end
end TypicalBH
