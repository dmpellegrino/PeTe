import Pair62
noncomputable section
namespace Helson
open Real Finset
variable {n : ℕ}

theorem choose_sum62 {ι α : Type} [DecidableEq ι] (q : ℝ) (l : List ι)
    (s : Finset α) (w : Finset ι → α → ℝ) (c : α → ℝ) :
    chooseAvg q l (fun U => ∑ j ∈ s, w U j * c j) =
      ∑ j ∈ s, chooseAvg q l (fun U => w U j) * c j := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    simp only [chooseAvg]
    rw [ih w,ih (fun U => w (insert i U)),mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

def restrictedWeight62 (U : Finset (Fin n)) (a : Fin n →₀ ℕ) :=
  log (1+∑ j ∈ U, (a j : ℝ))

theorem mean_symbol62 (q : ℝ) (a : Fin n →₀ ℕ) :
    chooseAvg q (List.finRange n) (fun U => restrictedWeight62 U a) = ell q a := by
  have e := ell_average q (fun j => a j)
  rw [split_inc] at e
  exact e

end Helson
