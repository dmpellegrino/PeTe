import LPChunks.Coloring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

open scoped BigOperators

namespace PTColoring

/-- A finite family of positive margins admits a common strictly
positive lower margin. -/
theorem finite_positive_margin {I : Type*} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i ∈ S, d ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨d, hd, hbound⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self _ _)
    refine ⟨min d (f a), lt_min_iff.mpr ⟨hd, hfa⟩, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hi
    · subst i
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound i hi)

/-- Approximate saturation is a finite union of closed coordinate
conditions. -/
def nearSaturated (M : ℕ) (d : ℝ) : Set (Fin M → ℝ) :=
  {x | ∃ S : Finset (Fin M), M ≤ 2*S.card ∧ ∀ i ∈ S, 1-d ≤ |x i|}

theorem near_saturated_closed (M : ℕ) (d : ℝ) :
    IsClosed (nearSaturated M d) := by
  classical
  let F : Finset (Fin M) → Set (Fin M → ℝ) := fun S =>
    if M ≤ 2*S.card then ⋂ i ∈ S, {x | 1-d ≤ |x i|} else ∅
  have hF : nearSaturated M d = ⋃ S, F S := by
    ext x
    simp [nearSaturated, F, Set.mem_iUnion, Set.mem_iInter]
  rw [hF]
  apply isClosed_iUnion_of_finite
  intro S
  dsimp [F]
  split_ifs
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact isClosed_le continuous_const (continuous_apply i).abs
  · exact isClosed_empty

theorem near_saturated_mono (M : ℕ) (d e : ℝ) (hde : d ≤ e) :
    nearSaturated M d ⊆ nearSaturated M e := by
  intro x hx
  obtain ⟨S, hS, hxS⟩ := hx
  exact ⟨S, hS, fun i hi => (by linarith only [hde, hxS i hi])⟩

/-- In the cube, arbitrary positive tolerances imply exact saturation.
The finite positive margin excludes every unsaturated coordinate. -/
theorem near_saturated_exact (M : ℕ) (x : Fin M → ℝ)
    (hx : ∀ i, |x i| ≤ 1)
    (hnear : ∀ d : ℝ, 0 < d → x ∈ nearSaturated M d) :
    x ∈ saturated M := by
  classical
  let U := Finset.univ.filter (fun i : Fin M => |x i| < 1)
  obtain ⟨d, hd, hmargin⟩ := finite_positive_margin U (fun i => 1-|x i|)
    (fun i hi => sub_pos.mpr (Finset.mem_filter.mp hi).2)
  obtain ⟨S, hS, hnearS⟩ := hnear (d/2) (by positivity)
  refine ⟨S, hS, ?_⟩
  intro i hi
  apply le_antisymm (hx i)
  by_contra hn
  have hu : i ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hn⟩
  have hm := hmargin i hu
  have hs := hnearS i hi
  linarith only [hd, hm, hs]

/-- Compactness removes the boundary tolerance from the approximate
finite coloring theorem. The approximate existence statement remains
an explicit hypothesis. -/
theorem finite_coloring_exact_of_approx {I : Type*}
    (M : ℕ) (S : Finset I) (v : I → Fin M → ℝ) (threshold : I → ℝ)
    (happrox : ∀ d : ℝ, 0 < d → ∃ x : Fin M → ℝ,
      (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ x ∈ nearSaturated M d ∧
      ∀ j ∈ S, |∑ i : Fin M, x i*v j i| ≤ threshold j) :
    ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ saturated M ∧ ∀ j ∈ S, |∑ i : Fin M, x i*v j i| ≤ threshold j := by
  classical
  let C : Set (Fin M → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  let T : I → Set (Fin M → ℝ) := fun j =>
    {x | |∑ i : Fin M, x i*v j i| ≤ threshold j}
  let K := C ∩ ⋂ j ∈ S, T j
  have hT : ∀ j, IsClosed (T j) := by
    intro j
    exact isClosed_le (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).mul continuous_const)).abs continuous_const
  have hC : IsCompact C := isCompact_Icc
  have hK : IsCompact K :=
    hC.inter_right (isClosed_iInter (fun j => isClosed_iInter (fun _ : j ∈ S => hT j)))
  let A : {d : ℝ // 0 < d} → Set (Fin M → ℝ) := fun d => nearSaturated M d.val
  have hA : ∀ d, IsClosed (A d) := fun d => near_saturated_closed M d.val
  have hfin : ∀ D : Finset {d : ℝ // 0 < d}, (K ∩ ⋂ j ∈ D, A j).Nonempty := by
    intro D
    obtain ⟨d, hd, hmin⟩ := finite_positive_margin D (fun j => j.val)
      (fun j _ => j.property)
    obtain ⟨x, hx, hs, ht⟩ := happrox d hd
    refine ⟨x, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    · simp only [Set.mem_iInter]
      exact ht
    · simp only [Set.mem_iInter]
      intro j hj
      exact near_saturated_mono M d j.val (hmin j hj) hs
  obtain ⟨x, hx, ha⟩ := hK.inter_iInter_nonempty A hA hfin
  have hcube : ∀ i, -1 ≤ x i ∧ x i ≤ 1 :=
    fun i => ⟨hx.1.1 i, hx.1.2 i⟩
  refine ⟨x, hcube, ?_, ?_⟩
  · apply near_saturated_exact M x (fun i => abs_le.mpr (hcube i))
    intro d hd
    exact Set.mem_iInter.mp ha ⟨d, hd⟩
  · have ht := hx.2
    simp only [Set.mem_iInter] at ht
    exact ht

#print axioms finite_positive_margin
#print axioms near_saturated_closed
#print axioms near_saturated_mono
#print axioms near_saturated_exact
#print axioms finite_coloring_exact_of_approx


/-- The dimension of an edge-walk direction space is bounded below
by the ambient dimension minus the number of frozen constraints.
The dimension theorem and the span estimate are from Mathlib. -/
theorem lm_free_dimension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E) :
    Module.finrank ℝ E ≤ S.card +
      Module.finrank ℝ (Submodule.span ℝ (↑S : Set E))ᗮ := by
  have hs : Module.finrank ℝ (Submodule.span ℝ (↑S : Set E)) ≤ S.card :=
    finrank_span_finset_le_card (R := ℝ) S
  rw [← Submodule.finrank_add_finrank_orthogonal
    (Submodule.span ℝ (↑S : Set E))]
  exact Nat.add_le_add_right hs _

/-- The scalar concentration bound, together with the exponential
budget in Lemma 2.1, bounds the expected number of tight constraints. -/
theorem lm_tight_constraint_budget {I : Type*}
    (S : Finset I) (lam prob : I → ℝ) (M : ℝ)
    (hprob : ∀ i ∈ S, prob i ≤ 2*Real.exp (-(lam i)^2/16))
    (hbudget : (∑ i ∈ S, Real.exp (-(lam i)^2/16)) ≤ M/16) :
    (∑ i ∈ S, prob i) ≤ M/8 := by
  calc
    _ ≤ ∑ i ∈ S, 2*Real.exp (-(lam i)^2/16) := Finset.sum_le_sum hprob
    _ = 2*(∑ i ∈ S, Real.exp (-(lam i)^2/16)) := by rw [Finset.mul_sum]
    _ ≤ 2*(M/16) := mul_le_mul_of_nonneg_left hbudget (by norm_num)
    _ = _ := by ring

/-- Energy accounting for the edge walk: the expected dimension at
each step is at least the ambient dimension less the final expected
numbers of frozen coordinates and tight discrepancy constraints.
The quantities are expectations, not individual sample values. -/
theorem lm_expected_frozen (M C F step energy : ℝ) (T : ℕ)
    (d : ℕ → ℝ) (hM : 0 < M) (hstep : 0 ≤ step)
    (horizon : 6 ≤ (T : ℝ)*step)
    (hd : ∀ k < T, M-F-C ≤ d k)
    (hC : C ≤ M/8)
    (henergy : step*(∑ k ∈ Finset.range T, d k) ≤ energy)
    (hupper : energy ≤ M) :
    M/2 < F := by
  by_contra hn
  have hF : F ≤ M/2 := le_of_not_gt hn
  have hD : 3*M/8 ≤ M-F-C := by linarith only [hF,hC]
  have hsum : (T : ℝ)*(3*M/8) ≤ ∑ k ∈ Finset.range T, d k := by
    calc
      _ = ∑ _k ∈ Finset.range T, 3*M/8 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hD.trans (hd k (Finset.mem_range.mp hk)))
  have hlow := mul_le_mul_of_nonneg_left hsum hstep
  have hh := mul_le_mul_of_nonneg_right horizon (show 0 ≤ 3*M/8 by positivity)
  nlinarith only [hlow,hh,henergy,hupper,hM]

/-- Extraction of a single nearly saturated feasible point from a
finite probability law. No independent assumption on the existence
of a nearly saturated point is used. -/
theorem lm_extract_feasible {I Ω : Type*} [Fintype Ω]
    (M : ℕ) (S : Finset I) (v : I → Fin M → ℝ) (threshold : I → ℝ)
    (delta : ℝ) (x : Ω → Fin M → ℝ) (w : Ω → ℝ)
    (frozen : Ω → Finset (Fin M))
    (hw : ∀ a, 0 ≤ w a) (hprob : (∑ a, w a) = 1)
    (hcube : ∀ a i, -1 ≤ x a i ∧ x a i ≤ 1)
    (hconstraints : ∀ a j, j ∈ S →
      |∑ i : Fin M, x a i*v j i| ≤ threshold j)
    (hfrozen : ∀ a i, i ∈ frozen a → 1-delta ≤ |x a i|)
    (hmean : (M : ℝ)/2 < ∑ a, w a*((frozen a).card : ℝ)) :
    ∃ y : Fin M → ℝ, (∀ i, -1 ≤ y i ∧ y i ≤ 1) ∧
      y ∈ nearSaturated M delta ∧
      ∀ j ∈ S, |∑ i : Fin M, y i*v j i| ≤ threshold j := by
  classical
  have hex : ∃ a : Ω, M ≤ 2*(frozen a).card := by
    by_contra hn
    push_neg at hn
    have hcard : ∀ a : Ω, ((frozen a).card : ℝ) ≤ (M : ℝ)/2 := by
      intro a
      have hcast : (2 : ℝ)*((frozen a).card : ℝ) < (M : ℝ) := by
        exact_mod_cast hn a
      linarith only [hcast]
    have hsum : (∑ a, w a*((frozen a).card : ℝ)) ≤ (M : ℝ)/2 := by
      calc
        _ ≤ ∑ a, w a*((M : ℝ)/2) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcard a) (hw a))
        _ = _ := by rw [← Finset.sum_mul, hprob, one_mul]
    linarith only [hsum,hmean]
  obtain ⟨a,ha⟩ := hex
  exact ⟨x a,hcube a,⟨frozen a,ha,hfrozen a⟩,hconstraints a⟩

/-- Connect finite approximate edge-walk estimates directly to the
exact finite partial coloring theorem, using the compactness proof
above. The remaining hypothesis is the finite walk construction
and its concentration/energy estimates for every positive tolerance. -/
theorem lm_exact_from_finite_walk {I : Type*}
    (M : ℕ) (S : Finset I) (v : I → Fin M → ℝ) (threshold : I → ℝ)
    (hwalk : ∀ delta : ℝ, 0 < delta →
      ∃ (n : ℕ) (x : Fin n → Fin M → ℝ) (w : Fin n → ℝ)
        (frozen : Fin n → Finset (Fin M)),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧
        (∀ a i, -1 ≤ x a i ∧ x a i ≤ 1) ∧
        (∀ a j, j ∈ S → |∑ i : Fin M, x a i*v j i| ≤ threshold j) ∧
        (∀ a i, i ∈ frozen a → 1-delta ≤ |x a i|) ∧
        (M : ℝ)/2 < ∑ a, w a*((frozen a).card : ℝ)) :
    ∃ y : Fin M → ℝ, (∀ i, -1 ≤ y i ∧ y i ≤ 1) ∧
      y ∈ saturated M ∧
      ∀ j ∈ S, |∑ i : Fin M, y i*v j i| ≤ threshold j := by
  apply finite_coloring_exact_of_approx M S v threshold
  intro delta hd
  obtain ⟨n,x,w,frozen,hw,hprob,hcube,hcon,hf,hmean⟩ := hwalk delta hd
  exact lm_extract_feasible M S v threshold delta x w frozen hw hprob hcube hcon hf hmean

#print axioms lm_free_dimension
#print axioms lm_tight_constraint_budget
#print axioms lm_expected_frozen
#print axioms lm_extract_feasible
#print axioms lm_exact_from_finite_walk


/-- A projected increment that is zero on frozen constraints and
small in every other normal direction preserves feasibility. -/
theorem lm_scalar_feasible_step (x u b delta : ℝ)
    (hx : |x| ≤ b) (hu : |u| ≤ delta)
    (hfrozen : b-delta ≤ |x| → u = 0) :
    |x+u| ≤ b ∧ (b-delta ≤ |x| → x+u = x) := by
  constructor
  · by_cases h : b-delta ≤ |x|
    · simpa only [hfrozen h, add_zero] using hx
    · have ha := abs_add_le x u
      linarith only [ha, hu, lt_of_not_ge h]
  · intro h
    rw [hfrozen h, add_zero]

/-- The slack in the time horizon and freezing tolerance gives
exactly the exponential denominator 16 of the manuscript. -/
theorem lm_tail_exponent (lam delta V : ℝ)
    (hl : 1 ≤ lam) (hd : 0 ≤ delta ∧ delta ≤ 1/16)
    (hV : 0 < V) (hV7 : V ≤ 7) :
    Real.exp (-(lam-delta)^2/(2*V)) ≤ Real.exp (-lam^2/16) := by
  have hld : 15*lam/16 ≤ lam-delta := by linarith only [hl,hd.2]
  have hpos : 0 ≤ 15*lam/16 := by linarith only [hl]
  have hs : (15*lam/16)^2 ≤ (lam-delta)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hld)
      (add_nonneg (hpos.trans hld) hpos)
    nlinarith only [hh]
  have hmul := mul_le_mul_of_nonneg_right hV7 (sq_nonneg lam)
  have hr : (lam^2/16)*(2*V) ≤ (lam-delta)^2 := by
    nlinarith only [hs,hmul,sq_nonneg lam]
  have hquot := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hV)).2 hr
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  simpa only [neg_div] using neg_le_neg hquot

/-- Small thresholds are handled by the trivial probability bound;
there is no division by a possibly zero threshold. -/
theorem lm_small_threshold (lam : ℝ) (hl : 0 ≤ lam) (hu : lam ≤ 1) :
    1 ≤ 2*Real.exp (-lam^2/16) := by
  have hs : lam^2 ≤ 1 := by
    nlinarith only [hl,hu,mul_nonneg hl (sub_nonneg.mpr hu)]
  have he := Real.add_one_le_exp (-lam^2/16)
  linarith only [hs,he]

/-- A finite weighted version of the two-sided Chernoff argument.
The exponential-moment hypotheses apply to both signs. -/
theorem lm_finite_chernoff {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (a V : ℝ) (ha : 0 ≤ a) (hV : 0 < V)
    (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ t : ℝ, (∑ i, w i*Real.exp (t*X i)) ≤
      Real.exp (V*t^2/2)) :
    (∑ i, if a ≤ |X i| then w i else 0) ≤
      2*Real.exp (-a^2/(2*V)) := by
  classical
  let t := a/V
  have ht : 0 ≤ t := div_nonneg ha hV.le
  have hp : ∀ i, (if a ≤ |X i| then w i else 0) ≤
      w i*(Real.exp (t*X i-t*a)+Real.exp (-t*X i-t*a)) := by
    intro i
    by_cases hi : a ≤ |X i|
    · rw [if_pos hi]
      have hsign : 0 ≤ X i ∨ X i ≤ 0 := le_total 0 (X i)
      have hsum : 1 ≤ Real.exp (t*X i-t*a)+Real.exp (-t*X i-t*a) := by
        rcases hsign with h | h
        · rw [abs_of_nonneg h] at hi
          have hh : 0 ≤ t*X i-t*a :=
            sub_nonneg.mpr (mul_le_mul_of_nonneg_left hi ht)
          have he : 1 ≤ Real.exp (t*X i-t*a) := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr hh
          linarith only [he, Real.exp_nonneg (-t*X i-t*a)]
        · rw [abs_of_nonpos h] at hi
          have hh := mul_le_mul_of_nonneg_left hi ht
          have he : 1 ≤ Real.exp (-t*X i-t*a) := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            nlinarith only [hh]
          linarith only [he, Real.exp_nonneg (t*X i-t*a)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsum (hw i)
    · rw [if_neg hi]
      exact mul_nonneg (hw i) (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hsum : (∑ i, w i*(Real.exp (t*X i-t*a)+Real.exp (-t*X i-t*a))) =
      Real.exp (-t*a)*((∑ i, w i*Real.exp (t*X i))+
        (∑ i, w i*Real.exp ((-t)*X i))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show t*X i-t*a = -t*a+t*X i by ring,
      show -t*X i-t*a = -t*a+(-t)*X i by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hbound : (∑ i, w i*Real.exp (t*X i))+
      (∑ i, w i*Real.exp ((-t)*X i)) ≤ 2*Real.exp (V*t^2/2) := by
    have h1 := hm t
    have h2 := hm (-t)
    rw [neg_sq] at h2
    linarith only [h1,h2]
  calc
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hp i)
    _ = _ := hsum
    _ ≤ Real.exp (-t*a)*(2*Real.exp (V*t^2/2)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
    _ = 2*Real.exp (-a^2/(2*V)) := by
      have he : -t*a+V*t^2/2 = -a^2/(2*V) := by
        dsimp [t]
        field_simp [ne_of_gt hV]; ring
      rw [← he, Real.exp_add]
      ring

/-- Combine the large- and small-threshold bounds for a frozen
constraint whose final evaluation still has the freezing magnitude. -/
theorem lm_frozen_probability {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (frozen : Ω → Prop) [DecidablePred frozen]
    (lam delta V : ℝ) (hl : 0 ≤ lam)
    (hd : 0 ≤ delta ∧ delta ≤ 1/16)
    (hV : 0 < V) (hV7 : V ≤ 7)
    (hw : ∀ i, 0 ≤ w i) (hs : (∑ i, w i) = 1)
    (hf : ∀ i, frozen i → lam-delta ≤ |X i|)
    (hm : ∀ t : ℝ, (∑ i, w i*Real.exp (t*X i)) ≤
      Real.exp (V*t^2/2)) :
    (∑ i, if frozen i then w i else 0) ≤ 2*Real.exp (-lam^2/16) := by
  classical
  by_cases h : lam ≤ 1
  · have hsum : (∑ i, if frozen i then w i else 0) ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> simp [hw i]
    rw [hs] at hsum
    exact hsum.trans (lm_small_threshold lam hl h)
  · have h1 : 1 ≤ lam := le_of_lt (lt_of_not_ge h)
    have ha : 0 ≤ lam-delta := by linarith only [h1,hd.2]
    have hsum : (∑ i, if frozen i then w i else 0) ≤
        ∑ i, if lam-delta ≤ |X i| then w i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : frozen i
      · rw [if_pos hi, if_pos (hf i hi)]
      · rw [if_neg hi]
        split_ifs <;> simp [hw i]
    exact hsum.trans ((lm_finite_chernoff w X (lam-delta) V ha hV hw hm).trans
      (mul_le_mul_of_nonneg_left (lm_tail_exponent lam delta V h1 hd hV hV7) (by norm_num)))

#print axioms lm_scalar_feasible_step
#print axioms lm_tail_exponent
#print axioms lm_small_threshold
#print axioms lm_finite_chernoff
#print axioms lm_frozen_probability


/-- Expectation over n independent choices from a fixed finite
alphabet. The state may be infinite-dimensional; the randomness
is finite. A time counter can be included in the state. -/
noncomputable def lmWalkAverage {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ) :
    ℕ → X → ℝ
  | 0, x => f x
  | n+1, x => ∑ b, w b*lmWalkAverage w next f n (next x b)

/-- Iterating the conditional exponential-moment bound on a finite
branching tree requires no measure-theoretic martingale machinery. -/
theorem lm_walk_multiplicative {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hw : ∀ b, 0 ≤ w b)
    (hstep : ∀ x, (∑ b, w b*f (next x b)) ≤ c*f x)
    (n : ℕ) (x : X) :
    lmWalkAverage w next f n x ≤ c^n*f x := by
  induction n generalizing x with
  | zero => simp [lmWalkAverage]
  | succ n ih =>
    rw [lmWalkAverage]
    calc
      _ ≤ ∑ b, w b*(c^n*f (next x b)) :=
        Finset.sum_le_sum (fun b _ =>
          mul_le_mul_of_nonneg_left (ih (next x b)) (hw b))
      _ = c^n*(∑ b, w b*f (next x b)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ ≤ c^n*(c*f x) :=
        mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hc n)
      _ = _ := by rw [pow_succ]; ring

/-- Conditional additive drift accumulates along the same finite
tree; the weights form a probability vector. -/
theorem lm_walk_additive_drift {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (f : X → ℝ)
    (d : ℝ) (hw : ∀ b, 0 ≤ w b) (hs : (∑ b, w b) = 1)
    (hstep : ∀ x, f x+d ≤ ∑ b, w b*f (next x b))
    (n : ℕ) (x : X) :
    f x+(n : ℝ)*d ≤ lmWalkAverage w next f n x := by
  induction n generalizing x with
  | zero => simp [lmWalkAverage]
  | succ n ih =>
    rw [lmWalkAverage, Nat.cast_succ]
    calc
      _ = (f x+d)+(n : ℝ)*d := by ring
      _ ≤ (∑ b, w b*f (next x b))+(n : ℝ)*d :=
        add_le_add_right (hstep x) _
      _ = ∑ b, w b*(f (next x b)+(n : ℝ)*d) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun b _ =>
        mul_le_mul_of_nonneg_left (ih (next x b)) (hw b))

/-- Exact one-step scalar quadratic energy under a centered finite
increment. This will be applied coordinate by coordinate. -/
theorem lm_centered_scalar_energy {B : Type*} [Fintype B]
    (w u : B → ℝ) (x gamma : ℝ)
    (hs : (∑ b, w b) = 1)
    (hmean : (∑ b, w b*u b) = 0) :
    (∑ b, w b*(x+gamma*u b)^2) =
      x^2+gamma^2*(∑ b, w b*(u b)^2) := by
  calc
    _ = ∑ b, (w b*x^2+(2*x*gamma)*(w b*u b)+gamma^2*(w b*(u b)^2)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hs, hmean, one_mul, mul_zero, add_zero]

/-- Repeated conditional exponential bounds imply the desired
finite-time MGF estimate for the scalar position. -/
theorem lm_walk_mgf {X B : Type*} [Fintype B]
    (w : B → ℝ) (next : X → B → X) (position : X → ℝ)
    (gamma t : ℝ) (hw : ∀ b, 0 ≤ w b)
    (hstep : ∀ x, (∑ b, w b*Real.exp (t*(position (next x b)-position x))) ≤
      Real.exp (gamma^2*t^2/2))
    (n : ℕ) (x : X) (hx : position x = 0) :
    lmWalkAverage w next (fun y => Real.exp (t*position y)) n x ≤
      Real.exp ((n : ℝ)*gamma^2*t^2/2) := by
  have hcond : ∀ y, (∑ b, w b*Real.exp (t*position (next y b))) ≤
      Real.exp (gamma^2*t^2/2)*Real.exp (t*position y) := by
    intro y
    calc
      _ = Real.exp (t*position y)*
        (∑ b, w b*Real.exp (t*(position (next y b)-position y))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [show t*position (next y b) =
            t*position y+t*(position (next y b)-position y) by ring, Real.exp_add]
          ring
      _ ≤ Real.exp (t*position y)*Real.exp (gamma^2*t^2/2) :=
        mul_le_mul_of_nonneg_left (hstep y) (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  have h := lm_walk_multiplicative w next (fun y => Real.exp (t*position y))
    (Real.exp (gamma^2*t^2/2)) (Real.exp_nonneg _) hw hcond n x
  rw [hx, mul_zero, Real.exp_zero, mul_one, ← Real.exp_nat_mul] at h
  have he : (n : ℝ)*(gamma^2*t^2/2) = (n : ℝ)*gamma^2*t^2/2 := by ring
  rw [he] at h
  exact h

/-- Finite symmetric signs have exact centered first and second
moments. Here a positive and negative sign have probability 1/2. -/
theorem lm_symmetric_sign_moments (x a : ℝ) :
    ((x+a)+(x-a))/2 = x ∧
      ((x+a)^2+(x-a)^2)/2 = x^2+a^2 := by
  constructor <;> ring

#print axioms lm_walk_multiplicative
#print axioms lm_walk_additive_drift
#print axioms lm_centered_scalar_energy
#print axioms lm_walk_mgf
#print axioms lm_symmetric_sign_moments

end PTColoring

