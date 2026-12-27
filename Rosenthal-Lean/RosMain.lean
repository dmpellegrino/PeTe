import RosUpper
import RosNorm
import RosReverse
open scoped ENNReal
open RosComplex RosUpper
namespace RosMain
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def Fits (F : Type) [NormedField F] (n N : ℕ) (w D : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ T : (Fin n → F) →ₗ[F] (Fin N → F), ∀ x,
    a * ros p w x ≤ lp p (T x) ∧ lp p (T x) ≤ a * D * ros p w x

theorem upper_sections (hp : 2 < p.toReal) (hs0 : ∃ C : ℝ, 1 ≤ C ∧ RosMiddle.Sections p.toReal C) :
    ∃ D₀ H : ℝ, 1 ≤ D₀ ∧ 1 ≤ H ∧ ∀ D ≥ D₀, ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w →
      ∃ N : ℕ, (N:ℝ) ≤ H * target p.toReal w n ∧ Fits p ℝ n N w D ∧ Fits p ℂ n N w D := by
  obtain ⟨H,hH,h⟩ := powered_sections hp hs0
  let B := H^(1/p.toReal)
  have h0 : 0 < H := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max 1 (4*B),H,le_max_left _ _,hH,?_⟩
  intro D hD n hn w hw
  have hd := (le_max_right _ _).trans hD
  obtain ⟨N,hN,a,ha,T,hT⟩ := h n hn w hw
  obtain ⟨S,hS⟩ := RosNorm.normalise hp hw ha hH T hT
  refine ⟨N,hN,⟨1,zero_lt_one,S,?_⟩,⟨1/2,by norm_num,extension S,?_⟩⟩
  · intro x
    exact ⟨(hS x).1,(hS x).2.trans (mul_le_mul_of_nonneg_right
      (show B ≤ 1*D by linarith) (le_max_of_le_left (norm_nonneg _)))⟩
  · intro z
    obtain ⟨hl,hu⟩ := transfer p (by linarith) hw zero_le_one hB S hS z
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by linarith) (le_max_of_le_left (norm_nonneg _)))⟩

theorem upper {c : ℝ} (hp : 2 < p.toReal) (hc : 0 < c) (flm : RosEuclid.FLM p.toReal c) :
    ∃ D₀ H : ℝ, 1 ≤ D₀ ∧ 1 ≤ H ∧ ∀ D ≥ D₀, ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w →
      ∃ N : ℕ, (N:ℝ) ≤ H * target p.toReal w n ∧ Fits p ℝ n N w D ∧ Fits p ℂ n N w D :=
  upper_sections p hp (RosEuclid.euclidean hp hc flm)
#print axioms upper

def JS : Prop := ∀ D : ℝ, 1 ≤ D → ∃ c : ℝ, 0 < c ∧
  ∀ n N : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 → Fits p ℝ n N w D →
    c * min (w^(2*p.toReal) * (n:ℝ)^(p.toReal-1)) ((n:ℝ)^(p.toReal/2)) ≤ N

theorem injective {F : Type} [NormedField F] {n N : ℕ} {w a : ℝ} (ha : 0 < a)
    (T : (Fin n → F) →ₗ[F] (Fin N → F)) (h : ∀ x, a * ros p w x ≤ lp p (T x)) :
    Function.Injective T := by
  apply (injective_iff_map_eq_zero T).mpr
  intro x hx
  have he := h x
  rw [hx, show lp p (0 : Fin N → F) = 0 from norm_zero] at he
  have h0 : lp p x ≤ 0 := (le_max_left _ _).trans (nonpos_of_mul_nonpos_right he ha)
  have hf : (WithLp.equiv p (Fin n → F)).symm x = 0 := norm_le_zero_iff.mp h0
  exact congrArg (WithLp.equiv p (Fin n → F)) hf

theorem lowerReal (js : JS p) {D : ℝ} (hd : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Fits p ℝ n N w D → c * target p.toReal w n ≤ N := by
  obtain ⟨c,hc,h⟩ := js D hd
  refine ⟨min 1 c / 2,by positivity,?_⟩
  intro n N hn w hw hw' hT
  have ht := h n N hn w hw hw' hT
  obtain ⟨a,ha,T,H⟩ := hT
  exact RosScale.dimension_lower T (injective p ha T (fun x => (H x).1)) hc ht

theorem lower (hp : 2 < p.toReal) (js : JS p) {D : ℝ} (hd : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ n N : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Fits p ℝ n N w D ∨ Fits p ℂ n N w D → c * target p.toReal w n ≤ N := by
  let f := (2:ℝ)^(-(1/2-1/p.toReal))
  have hf : 0 < f := by unfold f; positivity
  obtain ⟨c,hc,h⟩ := lowerReal p js hd
  obtain ⟨k,hk,g⟩ := lowerReal p js (le_max_left 1 (D/f))
  refine ⟨min c (k/2),by positivity,?_⟩
  intro n N hn w hw hw'
  have ht : 0 ≤ target p.toReal w n := by unfold target; positivity
  rintro (H|⟨a,ha,T,hT⟩)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans (h n N hn w hw hw' H)
  have he : Fits p ℝ n (N+N) w (max 1 (D/f)) := by
    refine ⟨f*a,by positivity,RosReverse.restrictSplit T,?_⟩
    intro x
    obtain ⟨hl,hu⟩ := RosReverse.reverse_transfer p hp.le T hT x
    have hscale : a*D ≤ f*a*max 1 (D/f) := by
      calc
        _ = f*a*(D/f) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right hscale (le_max_of_le_left (norm_nonneg _)))⟩
  have hN := g n (N+N) hn w hw hw' he
  rw [Nat.cast_add] at hN
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) ht).trans (by linarith)
#print axioms lower

def Optimal (F : Type) [NormedField F] (n : ℕ) (w D c H : ℝ) : Prop :=
  ∃ N : ℕ, IsLeast {M : ℕ | Fits p F n M w D} N ∧
    c * target p.toReal w n ≤ N ∧ (N:ℝ) ≤ H * target p.toReal w n

omit [Fact (1 ≤ p)] in
lemma least {F : Type} [NormedField F] {n N : ℕ} {w D c H : ℝ}
    (hf : Fits p F n N w D) (hu : (N:ℝ) ≤ H * target p.toReal w n)
    (hl : ∀ M : ℕ, Fits p F n M w D → c * target p.toReal w n ≤ M) :
    Optimal p F n w D c H := by
  classical
  have he : ∃ M, Fits p F n M w D := ⟨N,hf⟩
  exact ⟨Nat.find he, ⟨Nat.find_spec he, fun _ h => Nat.find_min' he h⟩,
    hl _ (Nat.find_spec he), (Nat.cast_le.mpr (Nat.find_min' he hf)).trans hu⟩

theorem theoremA {c₀ : ℝ} (hp : 2 < p.toReal) (hc₀ : 0 < c₀)
    (flm : RosEuclid.FLM p.toReal c₀) (js : JS p) :
    ∃ D₀ H : ℝ, 1 ≤ D₀ ∧ 1 ≤ H ∧ ∀ D ≥ D₀, ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      Optimal p ℝ n w D c H ∧ Optimal p ℂ n w D c H := by
  obtain ⟨D₀,H,hD,hH,hu⟩ := upper p hp hc₀ flm
  refine ⟨D₀,H,hD,hH,?_⟩
  intro D hd
  obtain ⟨c,hc,hl⟩ := lower p hp js (hD.trans hd)
  refine ⟨c,hc,?_⟩
  intro n hn w hw hw'
  obtain ⟨N,hN,hr,hz⟩ := hu D hd n hn w hw
  exact ⟨least p hr hN (fun M hf => hl n M hn w hw hw' (.inl hf)),
         least p hz hN (fun M hf => hl n M hn w hw hw' (.inr hf))⟩
#print axioms theoremA
end RosMain
