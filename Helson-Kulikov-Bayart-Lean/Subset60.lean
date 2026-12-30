import Multiplier60
noncomputable section
namespace Helson
open Finset Real
variable {ι : Type} [DecidableEq ι] {q : ℝ}

def chooseAvg (q : ℝ) : List ι → (Finset ι → ℝ) → ℝ
  | [], f => f ∅
  | i::l, f => (1-q)*chooseAvg q l f + q*chooseAvg q l (fun s => f (insert i s))

def costAvg (q : ℝ) : List ι → (Finset ι → ℝ) → ℝ
  | [], _ => 0
  | i::l, h => (1-q)*costAvg q l (fun s => h (insert i s)) + q*costAvg q l h +
    q*(chooseAvg (1-q) l (fun s => h (insert i s)) - chooseAvg (1-q) l h)

def diminishing (h : Finset ι → ℝ) :=
  ∀ i, ∀ s t : Finset ι, s ⊆ t → 0 ≤ h (insert i t)-h t ∧
    h (insert i t)-h t ≤ h (insert i s)-h s

theorem avg_dec (hq : 0 < q) (hu : q ≤ 1/2) (l : List ι) (f g : Finset ι → ℝ)
    (hd : ∀ s t, s ⊆ t → f t-g t ≤ f s-g s) :
    chooseAvg (1-q) l f - chooseAvg (1-q) l g ≤ chooseAvg q l f - chooseAvg q l g := by
  induction l generalizing f g with
  | nil => simp [chooseAvg]
  | cons i l ih =>
    have aux (k : List ι) (a b c d : Finset ι → ℝ) (h : ∀ s, a s-b s ≤ c s-d s) :
        chooseAvg q k a-chooseAvg q k b ≤ chooseAvg q k c-chooseAvg q k d := by
      induction k generalizing a b c d with
      | nil => exact h ∅
      | cons j k e =>
        simp only [chooseAvg]
        linarith only [mul_le_mul_of_nonneg_left (e a b c d h) (by linarith : 0 ≤ 1-q),
          mul_le_mul_of_nonneg_left (e (fun s => a (insert j s)) (fun s => b (insert j s))
            (fun s => c (insert j s)) (fun s => d (insert j s)) fun s => h _) hq.le]
    let a := fun s => f (insert i s)
    let b := fun s => g (insert i s)
    have h₁ := ih f g hd
    have h₂ := ih a b (fun _ _ h => hd _ _ (insert_subset_insert i h))
    have h₃ := aux l a b f g (fun s => hd s _ (subset_insert i s))
    simp only [chooseAvg]
    unfold a b at h₂ h₃
    linarith only [mul_le_mul_of_nonneg_left h₁ hq.le,
      mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1-q),
      mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 1-2*q)]

theorem subset_disjoint (hq : 0 < q) (hu : q ≤ 1/2) (l : List ι)
    (h : Finset ι → ℝ) (hd : diminishing h) :
    (1-2*q)*costAvg q l h ≤ q*(h l.toFinset - chooseAvg q l h) := by
  induction l generalizing h with
  | nil => simp [costAvg,chooseAvg]
  | cons i l ih =>
    let f := fun s => h (insert i s)
    have hf : diminishing f := by
      intro j s t ht
      unfold f
      simp only [insert_comm i j]
      exact hd j _ _ (insert_subset_insert i ht)
    have h₁ := ih f hf
    have h₂ := ih h hd
    have h₃ := avg_dec hq hu l f h (fun s t e => (hd i s t e).2)
    have h₄ := (hd i l.toFinset _ (Subset.refl _)).1
    simp only [List.toFinset_cons,costAvg,chooseAvg]
    unfold f at h₁ h₃
    linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1-q),
      mul_le_mul_of_nonneg_left h₂ hq.le,
      mul_le_mul_of_nonneg_left h₃ (mul_nonneg hq.le (by linarith : 0 ≤ 1-2*q)),
      mul_nonneg (sq_nonneg q) h₄]

#print axioms subset_disjoint
end Helson
