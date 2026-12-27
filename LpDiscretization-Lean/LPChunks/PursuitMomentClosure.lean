import LPChunks.PursuitColumnBudget

open scoped BigOperators

namespace PTInterlace

/-- The four terms in the exact Gram identity give the next moment
radius 4T. The previous moment of the starting evaluation is
explicit, rather than inferred from a pointwise approximation. -/
theorem pursuit_next_moment {M : ℕ}
    (v a z b d : Fin M → ℝ) (Q T : ℝ)
    (hQ : 1 ≤ Q) (hT : 0 < T)
    (hv : (∑ j, |v j|^Q) ≤ T^Q)
    (ha : (∑ j, |a j|^Q) ≤ T^Q)
    (hz : (∑ j, |z j|^Q) ≤ T^Q)
    (hb : (∑ j, |b j|^Q) ≤ T^Q)
    (hid : ∀ j, v j = a j+d j+z j+b j) :
    (∑ j, |d j|^Q) ≤ (4*T)^Q := by
  have hna : (∑ j, |(-a) j|^Q) ≤ T^Q := by
    simpa only [Pi.neg_apply, abs_neg] using ha
  have hnz : (∑ j, |(-z) j|^Q) ≤ T^Q := by
    simpa only [Pi.neg_apply, abs_neg] using hz
  have hnb : (∑ j, |(-b) j|^Q) ≤ T^Q := by
    simpa only [Pi.neg_apply, abs_neg] using hb
  have h1 := finite_power_budget_add v (-a) Q T T hQ hT hT hv hna
  have h2 := finite_power_budget_add (v+(-a)) (-z) Q (T+T) T hQ
    (add_pos hT hT) hT h1 hnz
  have h3 := finite_power_budget_add (v+(-a)+(-z)) (-b) Q (T+T+T) T hQ
    (by positivity) hT h2 hnb
  have he : v+(-a)+(-z)+(-b) = d := by
    funext j
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [hid j]
    ring
  have hT4 : T+T+T+T = 4*T := by ring
  rw [← he, ← hT4]
  exact h3

/-- The pointwise error contains the terminal residual and the
normal term, plus the approximation of the original test by the mean. -/
theorem pursuit_final_error (original mean selected next residual normal e : ℝ)
    (hmean : |original-mean| ≤ e)
    (hr : |residual| ≤ e) (hn : |normal| ≤ e/2)
    (hid : mean = selected+next+residual+normal) :
    |original-selected-next| ≤ 5*e/2 := by
  have he : original-selected-next = (original-mean)+residual+normal := by
    linarith only [hid]
  rw [he]
  exact pursuit_residual_bound _ _ _ e hmean hr hn

#print axioms pursuit_next_moment
#print axioms pursuit_final_error

end PTInterlace

