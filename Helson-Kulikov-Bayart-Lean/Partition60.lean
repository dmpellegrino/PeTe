import Subset60
noncomputable section
namespace Helson
open Finset Real
variable {ι : Type} [DecidableEq ι] {q : ℝ}

def splitAvg (q : ℝ) : List ι → (Finset ι → Finset ι → ℝ) → ℝ
  | [], f => f ∅ ∅
  | i::l, f => (1-q)*splitAvg q l (fun u s => f u (insert i s)) +
      q*splitAvg q l (fun u s => f (insert i u) s)

theorem split_inc (q : ℝ) (l : List ι) (h : Finset ι → ℝ) :
    splitAvg q l (fun u _ => h u) = chooseAvg q l h := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih => simp only [splitAvg,chooseAvg,ih]

theorem split_add (q : ℝ) (l : List ι) (f g : Finset ι → Finset ι → ℝ) (a b : ℝ) :
    splitAvg q l (fun u s => a*f u s+b*g u s) =
      a*splitAvg q l f+b*splitAvg q l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [splitAvg]
    rw [ih (fun u s => f u (insert i s)) (fun u s => g u (insert i s)),
      ih (fun u s => f (insert i u) s) (fun u s => g (insert i u) s)]
    ring

theorem split_out (q : ℝ) (l : List ι) (h : Finset ι → ℝ) :
    splitAvg q l (fun _ s => h s) = chooseAvg (1-q) l h := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    simp only [splitAvg,chooseAvg,ih]
    ring

theorem split_congr (q : ℝ) (l : List ι) (f g : Finset ι → Finset ι → ℝ)
    (he : ∀ u s, u ⊆ l.toFinset → f u s = g u s) : splitAvg q l f = splitAvg q l g := by
  induction l generalizing f g with
  | nil => exact he _ _ (empty_subset _)
  | cons i l ih =>
    simp only [splitAvg]
    rw [List.toFinset_cons] at he
    exact congrArg₂ (· + ·)
      (congrArg ((1-q)*·) (ih _ _ fun u s hu => he _ _ (hu.trans (subset_insert _ _))))
      (congrArg (q*·) (ih _ _ fun u s hu => he _ _ (insert_subset_insert i hu)))

def incrementSum (h : Finset ι → ℝ) (u s : Finset ι) :=
  ∑ j ∈ u, (h (insert j s)-h s)

theorem split_cost (q : ℝ) (l : List ι) (hn : l.Nodup) (h : Finset ι → ℝ) :
    splitAvg q l (incrementSum h) = costAvg q l h := by
  induction l generalizing h with
  | nil => simp [splitAvg,incrementSum,costAvg]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    let f := fun s => h (insert i s)
    have e : (fun u s => incrementSum h u (insert i s)) = incrementSum f := by
      funext u s
      simp only [incrementSum,f,insert_comm i]
    have b := split_congr q l (fun u s => incrementSum h (insert i u) s)
      (fun u s => 1*incrementSum h u s+1*(1*f s + (-1)*h s)) (by
        intro u s hu
        have hni : i ∉ u := fun h => hi (List.mem_toFinset.mp (hu h))
        dsimp only [incrementSum,f]
        rw [sum_insert hni]
        ring)
    simp only [splitAvg,costAvg]
    rw [e,b,split_add q l (incrementSum h) (fun _ s => 1*f s+(-1)*h s) 1 1,
      split_add q l (fun _ s => f s) (fun _ s => h s) 1 (-1),split_out,split_out,
      ih hl f,ih hl h]
    unfold f
    ring

theorem disjoint_average (hq : 0 < q) (hu : q ≤ 1/2) (l : List ι) (hn : l.Nodup)
    (h : Finset ι → ℝ) (hd : diminishing h) :
    (1-2*q)*splitAvg q l (incrementSum h) ≤
      q*(h l.toFinset - splitAvg q l (fun u _ => h u)) := by
  rw [split_cost q l hn, split_inc]
  exact subset_disjoint hq hu l h hd

#print axioms disjoint_average
end Helson
