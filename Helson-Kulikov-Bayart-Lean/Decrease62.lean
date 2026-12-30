import Linear62
import Entropy62
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Finset
variable {n : ℕ} {p κ : ℝ}

theorem submodular62 (hp : 1 < p) {q : (Fin n → ℂ) → ℝ}
    (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) (S T : Finset (Fin n)) :
    jointDeficit p (marg61 p q (S ∪ T)) + jointDeficit p (marg61 p q (S ∩ T)) ≤
      jointDeficit p (marg61 p q S) + jointDeficit p (marg61 p q T) := by
  have e (U : Finset (Fin n)) := split62 hp (marg61_cont hp cq U) (marg61_nonneg p hq U)
  rw [e (S ∪ T),e (S ∩ T),e S,e T]
  linarith only [info62 hp cq hq S T,linear_cancel62 hp cq hq S T]

theorem decreasing62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) (S T : Finset (Fin n)) (hst : S ⊆ T) (hi : i ∉ T) :
    setLoss61 p κ P (insert i T) - setLoss61 p κ P T ≤
      setLoss61 p κ P (insert i S) - setLoss61 p κ P S := by
  have hu : insert i S ∪ T = insert i T := by
    ext j
    simp only [Finset.mem_union,Finset.mem_insert]
    exact ⟨fun h => h.elim (Or.imp_right (fun hj => hst hj)) Or.inr,
      fun h => h.elim (fun e => Or.inl (Or.inl e)) Or.inr⟩
  have hd : insert i S ∩ T = S := by
    ext j
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hj,h⟩
      · exact (hi h).elim
      · exact hj
    · exact fun hj => ⟨Or.inr hj,hst hj⟩
  have h := submodular62 hp (polynomial_cont hk P) (polynomial_nonneg κ P) (insert i S) T
  rw [hu,hd] at h
  unfold setLoss61
  linarith only [h]

#print axioms decreasing62
end Helson
