import RosWeightedSymmetricBasisCost
open scoped ENNReal
namespace RosWeighted
noncomputable section

/-- The normalized-model conclusion of JMST, expressed as an explicit
hypothesis rather than an axiom. -/
def SymmetricClassificationConclusion (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (L : ℝ) : Prop :=
  ∃ w : ℝ, (n:ℝ)^(-(alpha p.toReal)) ≤ w ∧ w ≤ 1 ∧ SymmetricXModel p E n w L

/-- Corollary for K-symmetric Lp bases, conditional only on the stated
classification conclusion and the two FLM section inputs. Constants depend on
p, the classification distortion L, and the FLM constants a,c, not n or D. -/
theorem symmetricBasis_conditional_bounds (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (L a c : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hSize : SymmetricModelSectionSize p a) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n k : ℕ), 0 < n →
      SymmetricClassificationConclusion p E n L →
      EuclideanReduction E L c → MaximalEuclideanSection E k →
      (∀ d : ℝ, 1 ≤ d → ∀ N : ℕ, SpaceFits p E d N →
        b*symmetricBasisCost p.toReal n k d ≤ N) ∧
      (∀ d : ℝ, 2*L ≤ d → ∃ N : ℕ, SpaceFits p E d N ∧
        (N:ℝ) ≤ B*symmetricBasisCost p.toReal n k d) := by
  have hr : 0 < p.toReal := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨H,hH,hSection⟩ := symmetricBasis_weight_section_comparison p hp
  let a₀ := c*a
  let b₀ := H*L^2
  have ha₀ : 0 < a₀ := mul_pos hc ha
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  let A₀ := (max 1 a₀⁻¹)^p.toReal
  let C₀ := (max 1 b₀)^p.toReal*(2:ℝ)^(p.toReal-1)
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)) _
  have hC₀ : 0 < C₀ := mul_pos
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ _)) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  let Z := L^(2*p.toReal)
  have hZ : 0 < Z := Real.rpow_pos_of_pos hL0 _
  obtain ⟨hLower,hUpper⟩ := RosenthalV48TheoremA p hp
  obtain ⟨b₁,hb₁,hlo⟩ := hLower
  have h2 : (2:ℝ)^(1/p.toReal) < 2 := by
    calc
      _ < (2:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((div_lt_iff₀ hr).2 (by linarith))
      _ = 2 := Real.rpow_one _
  let ε := 2-(2:ℝ)^(1/p.toReal)
  have hε : 0 < ε := sub_pos.mpr h2
  obtain ⟨B₁,hB₁,hup⟩ := hUpper ε hε
  let b := b₁/(C₀*Z)
  let B := B₁*Z*A₀
  have hb : 0 < b := div_pos hb₁ (mul_pos hC₀ hZ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨b,B,hb,hB,?_⟩
  intro E instN instS n k hn hJMST hFLM hmax
  obtain ⟨w,hwlower,hw1,hmodel⟩ := hJMST
  have hw : 0 ≤ w := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hwlower
  have hweight := symmetricBasis_weight_normalization p hp n hn w hwlower
  have hcomp := hSection E n k w L c a hn hL hc ha hw hw1 hweight hmodel hmax hFLM hSize
  have hcst (d : ℝ) (hd : 0 < d) :
      F p (fun _ : Fin n => w) d ≤ A₀*symmetricBasisCost p.toReal n k d ∧
      symmetricBasisCost p.toReal n k d ≤ C₀*F p (fun _ : Fin n => w) d :=
    symmetricBasisCost_comparison p hp n k hn w d a₀ b₀ hw hd ha₀ hb₀ hcomp.1 hcomp.2
  have hw0 : ∀ _ : Fin n, 0 ≤ w := fun _ => hw
  have hw1' : ∀ _ : Fin n, w ≤ 1 := fun _ => hw1
  have hm : Antitone (fun _ : Fin n => w) := fun _ _ _ => le_rfl
  constructor
  · intro d hd N hf
    have hd0 : 0 < d := by linarith
    have hfX := symmetricBasis_transport_to_model p w L d hL hd hmodel hf
    have hlo' := hlo n N (fun _ => w) (L*d) hn (one_le_mul_of_one_le_of_one_le hL hd) hw0 hw1' hm (Or.inl hfX)
    have hF := F_scale p hp (fun _ : Fin n => w) hw0 d L hd0 hL
    have hh := mul_le_mul_of_nonneg_left ((hcst d hd0).2.trans (mul_le_mul_of_nonneg_left hF hC₀.le)) hb.le
    have he : b*(C₀*(Z*F p (fun _ : Fin n => w) (L*d))) = b₁*F p (fun _ : Fin n => w) (L*d) := by
      dsimp [b]
      field_simp [hC₀.ne',hZ.ne'] <;> ring
    exact (hh.trans_eq he).trans hlo'
  · intro d hd
    have hd0 : 0 < d := by linarith
    let t := d/L
    have ht : 2 ≤ t := (le_div_iff₀ hL0).2 (by simpa using hd)
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have ht' : (2:ℝ)^(1/p.toReal)+ε ≤ t := by dsimp [ε]; linarith
    obtain ⟨N,hN,hX⟩ := ((hup n hn (fun _ => w) hw0 hw1' hm).1 t ht').1
    have hfE := symmetricBasis_transport_from_model p w L t hL ht1 hmodel hX
    have he : L*t=d := by dsimp [t]; field_simp
    rw [he] at hfE
    have hF := F_scale p hp (fun _ : Fin n => w) hw0 t L ht0 hL
    rw [he] at hF
    refine ⟨N,hfE,hN.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_left (hcst d hd0).1 hZ.le)) hB₁.le).trans_eq
      (by dsimp [B]; ring)

#print axioms symmetricBasis_conditional_bounds
end
end RosWeighted
