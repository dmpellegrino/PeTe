module
public import APSS_TruncatedNet
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 1000000

@[expose] def supportedCappedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p c : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i ∉ S, x i = 0) ∧ cappedPowerBall p c x

@[expose] noncomputable def extendFromSupport {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : S → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ S then x ⟨i,h⟩ else 0

theorem extendFromSupport_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : S → ℝ) {p : ℝ} (hp : 0 < p) :
    ∑ i, |extendFromSupport S x i|^p = ∑ i : S, |x i|^p := by
  classical
  let f := fun i : ι => |extendFromSupport S x i|^p
  have hS : ∑ i ∈ S, f i = ∑ i, f i := Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => by simp [f,extendFromSupport,hi,Real.zero_rpow hp.ne'])
  change (∑ i, f i) = _
  rw [← hS,Finset.univ_eq_attach S,← Finset.sum_attach S f]
  simp [f,extendFromSupport]

theorem extendFromSupport_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x : S → ℝ) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (hx : cappedPowerBall p c x) :
    supportedCappedBall S p c (extendFromSupport S x) := by
  refine ⟨fun i hi => by simp [extendFromSupport,hi],?_⟩
  refine ⟨by rw [extendFromSupport_power S x hp]; exact hx.1,?_⟩
  intro i
  by_cases hi : i ∈ S
  · simpa [extendFromSupport,hi] using hx.2 ⟨i,hi⟩
  · simp [extendFromSupport,hi,Real.zero_rpow hp.ne',hc]

theorem exists_supportedCappedBall_halfNet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) :
    ∃ N : Finset (ι → ℝ), N.card ≤ 5^S.card ∧
      (∀ z ∈ N, supportedCappedBall S p c z) ∧
      ∀ x, supportedCappedBall S p c x → ∃ y ∈ N,
        supportedCappedBall S p c (fun i => 2*(x i-y i)) := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨N,hN,hmem,hcover⟩ := exists_cappedPowerBall_halfNet (ι := S) hp hc
  let K := N.image (extendFromSupport S)
  have hcard : K.card ≤ 5^S.card :=
    Finset.card_image_le.trans (by simpa only [Fintype.card_coe] using hN)
  refine ⟨K,hcard,?_,?_⟩
  · intro z hz
    change z ∈ N.image (extendFromSupport S) at hz
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
    rw [← he]
    exact extendFromSupport_mem S w hp0 hc.le (hmem w hw)
  · intro x hx
    let x' : S → ℝ := fun i => x i
    have hxe : extendFromSupport S x' = x := by
      funext i
      by_cases hi : i ∈ S
      · simp [extendFromSupport,hi,x']
      · simp [extendFromSupport,hi,hx.1 i hi]
    have hx' : cappedPowerBall p c x' := by
      refine ⟨?_,fun i => hx.2.2 i⟩
      rw [← extendFromSupport_power S x' hp0,hxe]
      exact hx.2.1
    obtain ⟨z,hz,herr⟩ := hcover x' hx'
    refine ⟨extendFromSupport S z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    have H := extendFromSupport_mem S _ hp0 hc.le herr
    have he : extendFromSupport S (fun i => 2*(x' i-z i)) =
        (fun i => 2*(x i-extendFromSupport S z i)) := by
      funext i
      by_cases hi : i ∈ S
      · simp [extendFromSupport,hi,x']
      · simp [extendFromSupport,hi,hx.1 i hi]
    rwa [he] at H

/-- Uniform in the matrix and in the opposing vector: the support net alone
suffices for discretizing the bilinear supremum with factor two. -/
theorem supportNet_bilinear_bound {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (S : Finset (Fin n)) {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c)
    (N : Finset (Fin n → ℝ))
    (hcover : ∀ x, supportedCappedBall S p c x → ∃ z ∈ N,
        supportedCappedBall S p c (fun i => 2*(x i-z i)))
    (y : Fin m → ℝ) (K : ℝ)
    (hK : ∀ z ∈ N, |massBilinear M z y| ≤ K) :
    ∀ x, supportedCappedBall S p c x → |massBilinear M x y| ≤ 2*K := by
  classical
  let D := {x : Fin n → ℝ | supportedCappedBall S p c x}
  let A := (fun x => |massBilinear M x y|) '' D
  have hD : D.Nonempty := ⟨0,by simp [D,supportedCappedBall,cappedPowerBall,Real.zero_rpow hp.ne',hc]⟩
  have hA : A.Nonempty := hD.image _
  have hb : BddAbove A := by
    refine ⟨∑ j, ∑ i, |M i j| *|y i|,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hx1 : ∀ j, |x j| ≤ 1 := by
      intro j
      have H := (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg (x k)) p)
        (Finset.mem_univ j)).trans (show ∑ j, |x j|^p ≤ 1 from hx.2.1)
      by_contra! h
      have h' := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) h hp
      rw [Real.one_rpow] at h'
      linarith
    unfold massBilinear
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hx1 j)) (abs_nonneg _)
  have hsup : sSup A ≤ K+(1/2:ℝ)*sSup A := by
    apply csSup_le hA
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,herr⟩ := hcover x hx
    have hsplit : massBilinear M x y = massBilinear M z y +
        (1/2:ℝ)*massBilinear M (fun i => 2*(x i-z i)) y := by
      unfold massBilinear
      simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    change |massBilinear M x y| ≤ _
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    exact add_le_add (hK z hz) (mul_le_mul_of_nonneg_left
      (le_csSup hb ⟨_,herr,rfl⟩) (by norm_num))
  intro x hx
  have H := le_csSup hb (show |massBilinear M x y| ∈ A from ⟨x,hx,rfl⟩)
  linarith

#print axioms extendFromSupport_power
#print axioms extendFromSupport_mem
#print axioms exists_supportedCappedBall_halfNet
#print axioms supportNet_bilinear_bound
end APSS
