import RosWeightedSymmetricBasisTransport
import RosWeightedGeomSectionUpper
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n k : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

def MaximalEuclideanSection (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Prop :=
  EuclideanFitsSpace E 2 k ∧ ∀ j : ℕ, EuclideanFitsSpace E 2 j → j ≤ k

/-- Precisely the external FLM distortion-reduction input used in the corollary. -/
def EuclideanReduction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L c : ℝ) : Prop :=
  ∀ j : ℕ, EuclideanFitsSpace E (L*2) j →
    ∃ i : ℕ, c*(j:ℝ) ≤ i ∧ EuclideanFitsSpace E 2 i

/-- Precisely the FLM section-size input for a symmetric weighted model. -/
def SymmetricModelSectionSize (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      (n:ℝ)^(2/p.toReal) ≤ (n:ℝ)*w^2 →
      ∃ j : ℕ, a*((n:ℝ)*w^2) ≤ j ∧ EuclideanFitsX p (fun _ : Fin n => w) 2 j

theorem symmetricBasis_section_model_upper (hp : 2 < p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (w : Fin n → ℝ) (D : ℝ), 0 ≤ D →
      EuclideanFitsX p w D k → (k:ℝ) ≤ C*D^2*((n:ℝ)^(2/p.toReal)+∑ i, (w i)^2) := by
  obtain ⟨C,hC,h⟩ := geom_section_upper p hp
  refine ⟨C,hC,?_⟩
  intro n k w D hD hs
  obtain ⟨a,ha,V,hV⟩ := hs
  let S := a⁻¹ • V
  have hS (u : Fin k → ℝ) : X p w (S u)=a⁻¹*X p w (V u) := by
    change X p w (a⁻¹ • V u) = _
    rw [X_smul]
    simp [Real.norm_eq_abs,abs_of_pos ha]
  apply h k n w D hD S
  intro u
  rw [hS,le_inv_mul_iff₀ ha,inv_mul_le_iff₀ ha]
  exact ⟨by simpa [mul_comm] using (hV u).1,by simpa [mul_assoc] using (hV u).2⟩

theorem symmetricBasis_weight_section_comparison (hp : 2 < p.toReal) :
    ∃ H : ℝ, 0 < H ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n k : ℕ) (w L c a : ℝ),
      0 < n → 1 ≤ L → 0 < c → 0 < a → 0 ≤ w → w ≤ 1 →
      (n:ℝ)^(2/p.toReal) ≤ (n:ℝ)*w^2 →
      SymmetricXModel p E n w L → MaximalEuclideanSection E k →
      EuclideanReduction E L c → SymmetricModelSectionSize p a →
      (c*a)*((n:ℝ)*w^2) ≤ k ∧ (k:ℝ) ≤ H*L^2*((n:ℝ)*w^2) := by
  obtain ⟨C,hC,hupper⟩ := symmetricBasis_section_model_upper p hp
  refine ⟨8*C,by positivity,?_⟩
  intro E instN instS n k w L c a hn hL hc ha hw hw1 hweight hmodel hmax hreduce hsize
  constructor
  · obtain ⟨j,hj,hX⟩ := hsize n hn w hw hw1 hweight
    have hE := symmetricBasis_section_from_model p w L 2 hL (by norm_num) hmodel hX
    obtain ⟨i,hi,hEs⟩ := hreduce j hE
    have hik : (i:ℝ) ≤ k := by exact_mod_cast hmax.2 i hEs
    calc
      (c*a)*((n:ℝ)*w^2) = c*(a*((n:ℝ)*w^2)) := by ring
      _ ≤ (k:ℝ) := (mul_le_mul_of_nonneg_left hj hc.le).trans (hi.trans hik)
  · have hX := symmetricBasis_section_to_model p w L 2 hL (by norm_num) hmodel hmax.1
    have h := hupper n k (fun _ => w) (L*2) (by positivity) hX
    simp [sum_const,nsmul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left (add_le_add_right hweight ((n:ℝ)*w^2))
      (show 0 ≤ C*(L*2)^2 by positivity)
    nlinarith

/-- The manuscript's normalization n^{-alpha} ≤ w implies the squared-weight
condition used in the section comparison. -/
theorem symmetricBasis_weight_normalization (hp : 2 < p.toReal) (n : ℕ) (hn : 0 < n)
    (w : ℝ) (hw : (n:ℝ)^(-(alpha p.toReal)) ≤ w) :
    (n:ℝ)^(2/p.toReal) ≤ (n:ℝ)*w^2 := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have h0 := Real.rpow_nonneg hn0.le (-(alpha p.toReal))
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hw 2) hn0.le
  rw [← Real.rpow_two,← Real.rpow_mul hn0.le] at hh
  have he : 1+(-(alpha p.toReal))*2 = 2/p.toReal := by unfold alpha; ring
  have heq := Real.rpow_add hn0 1 (-(alpha p.toReal)*2)
  rw [Real.rpow_one,he] at heq
  rw [← heq] at hh
  exact hh

#print axioms symmetricBasis_section_model_upper
#print axioms symmetricBasis_weight_section_comparison
#print axioms symmetricBasis_weight_normalization
end
end RosWeighted
