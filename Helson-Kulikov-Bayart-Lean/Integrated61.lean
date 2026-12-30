import Orbit61
import Unscaled61
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def sectionGain61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) (x : Fin n → ℂ) :=
  marg61 p (polynomialDensity κ P) S x *
    orbitGain p (polynomialDensity κ (section61 p κ P S x))

def sectionPair61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) (x : Fin n → ℂ) :=
  logPair p κ (maskPoly61 S x P)

theorem partition61 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (U S : Finset (Fin n)) (hd : Disjoint U S) (he : U ∪ S = univ)
    (hi : Integrable (sectionPair61 p κ P S) (bergmanLaw n p))
    (hg : Integrable (sectionGain61 p κ P S) (bergmanLaw n p))
    (hb : (∫ x, sectionGain61 p κ P S x ∂bergmanLaw n p) ≤ setLoss61 p κ P U) :
    (∫ x, sectionPair61 p κ P S x ∂bergmanLaw n p) ≤
      2*setLoss61 p κ P U + multiplierConstant/(p-1)^2 * incrementSum (setLoss61 p κ P) U S +
        multiplierConstant*log (exp 1/(p-1)) := by
  let B := multiplierConstant/(p-1)^2
  let C := multiplierConstant*log (exp 1/(p-1))
  have ha := joint_cont_integrable hp (marg61_cont hp (polynomial_cont (hp.trans_le hk) P) S)
  have hm := (marg61_mass hp (polynomial_cont (hp.trans_le hk) P) S).trans hn
  have hl := loss_integrable61 hp (hp.trans_le hk) hu P S
  have h1 := hg.const_mul (2:ℝ)
  have h2 := hl.const_mul B
  have h3 := ha.const_mul C
  refine (integral_mono hi ((h1.add h2).add h3) ?_).trans ?_
  · intro x
    refine (unscaled61 hp hk hu _ (sliceMass61 p κ P S x)).trans_eq ?_
    simp only [Pi.add_apply,sectionGain61,section61,B,C]
    ring
  rw [integral_add' (h1.add h2) h3,integral_add' h1 h2,
    integral_const_mul,integral_const_mul,integral_const_mul,hm,mul_one,
    summed_loss61 hp (hp.trans_le hk) hu P U S hd he]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl) le_rfl

#print axioms partition61

theorem section_average61 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hdec : ∀ i, ∀ S T : Finset (Fin n), S ⊆ T → i ∉ T →
      setLoss61 p κ P (insert i T) - setLoss61 p κ P T ≤
      setLoss61 p κ P (insert i S) - setLoss61 p κ P S)
    (hi : ∀ S, Integrable (sectionPair61 p κ P S) (bergmanLaw n p))
    (hg : ∀ S, Integrable (sectionGain61 p κ P S) (bergmanLaw n p))
    (hb : ∀ S, (∫ x, sectionGain61 p κ P S x ∂bergmanLaw n p) ≤ setLoss61 p κ P Sᶜ) :
    chooseAvg (sampleRate p) (List.finRange n)
      (fun U => ∫ x, sectionPair61 p κ P Uᶜ x ∂bergmanLaw n p) ≤
      2*jointDeficit p (polynomialDensity κ P) + multiplierConstant*log (exp 1/(p-1)) := by
  letI := bergman_law_probability n hp
  let h := setLoss61 p κ P
  have h0 (i) (S : Finset (Fin n)) : 0 ≤ h (insert i S) - h S := by
    by_cases e : i ∈ S
    · simp [e]
    exact (set_increment61 hp (hp.trans_le hk) hu P S e).2.2
  have hd : diminishing h := by
    intro i S T hst
    refine ⟨h0 i T,?_⟩
    by_cases e : i ∈ T
    · rw [insert_eq_of_mem e,sub_self]; exact h0 i S
    exact hdec i S T hst e
  have hall : (List.finRange n).toFinset = univ := by ext; simp
  have he : h (List.finRange n).toFinset = jointDeficit p (polynomialDensity κ P) := by
    rw [hall]
    unfold h setLoss61
    congr 1
    funext x
    have e (y : Fin n → ℂ) : mask61 univ x y = x := by funext i; simp [mask61]
    simp [marg61,e]
  rw [← he]
  apply averaged_reduction hp (hk.trans hu) _ (List.nodup_finRange n) h hd
  intro U S d e
  rw [hall] at e
  have hc : Uᶜ = S := by
    ext i
    simp only [mem_compl]
    exact ⟨fun h => (mem_union.mp (show i ∈ U ∪ S by rw [e]; simp)).resolve_left h,
      fun hs hi => disjoint_left.mp d hi hs⟩
  rw [hc]
  exact partition61 hp hk hu P hn U S d e (hi S) (hg S) (by simpa [← hc] using hb S)

#print axioms section_average61
end Helson
