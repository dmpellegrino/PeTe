import Absorption60
noncomputable section
namespace Helson
open Finset Real
variable {ι : Type} [DecidableEq ι] {q p : ℝ}

theorem choose_symbol (q : ℝ) (l : List ι) (hl : l.Nodup) (a : ι → ℝ) (f : ℝ → ℝ) :
    chooseAvg q l (fun u => f (∑ i ∈ u, a i)) = avg q (l.map a) f := by
  induction l generalizing f with
  | nil => simp [chooseAvg,avg]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have e := split_congr q l (fun u _ => f (∑ j ∈ insert i u, a j))
      (fun u _ => f (a i + ∑ j ∈ u, a j)) (by
        intro u s hu
        have hni : i ∉ u := fun h => hi (List.mem_toFinset.mp (hu h))
        exact congrArg f (sum_insert hni))
    rw [split_inc,split_inc] at e
    simp only [List.map_cons,chooseAvg,avg]
    rw [e,ih hn f,ih hn (fun x => f (a i+x))]

theorem ell_average {n : ℕ} (q : ℝ) (a : Fin n → ℕ) :
    splitAvg q (List.finRange n) (fun u _ => log (1+∑ i ∈ u, (a i : ℝ))) = ell q a := by
  rw [split_inc,choose_symbol q _ (List.nodup_finRange n) (fun i => (a i : ℝ))
    (fun x => log (1+x))]
  simp [ell,List.finRange,List.map_ofFn,Function.comp_def]

theorem split_bound (hq : 0 < q) (hu : q ≤ 1) (l : List ι) (hl : l.Nodup)
    (f g : Finset ι → Finset ι → ℝ) (C : ℝ)
    (he : ∀ u s, Disjoint u s → u ∪ s = l.toFinset → f u s ≤ g u s+C) :
    splitAvg q l f ≤ splitAvg q l g+C := by
  induction l generalizing f g with
  | nil => exact he ∅ ∅ (by simp) (by simp)
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have notin (u s : Finset ι) (e : u ∪ s = l.toFinset) : i ∉ u ∧ i ∉ s := by
      have h : i ∉ u ∪ s := by simpa [e] using hi
      simpa using h
    have a := ih hn (fun u s => f u (insert i s)) (fun u s => g u (insert i s))
      (fun u s d e => he _ _ (by simp [d,(notin u s e).1]) (by simp [e]))
    have b := ih hn (fun u s => f (insert i u) s) (fun u s => g (insert i u) s)
      (fun u s d e => he _ _ (by simp [d,(notin u s e).2]) (by simp [e]))
    simp only [splitAvg]
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left b hq.le]

theorem averaged_reduction (hp : 1 < p) (hu : p ≤ 2) (l : List ι) (hl : l.Nodup)
    (h : Finset ι → ℝ) (hd : diminishing h) (F : Finset ι → ℝ)
    (hf : ∀ u s, Disjoint u s → u ∪ s = l.toFinset →
      F u ≤ 2*h u + multiplierConstant/(p-1)^2*incrementSum h u s +
        multiplierConstant*log (exp 1/(p-1))) :
    chooseAvg (sampleRate p) l F ≤ 2*h l.toFinset + multiplierConstant*log (exp 1/(p-1)) := by
  obtain ⟨hq,hb,_⟩ := sample_bounds hp hu
  have e := split_bound hq (by linarith) l hl (fun u _ => F u)
    (fun u s => 2*h u + multiplierConstant/(p-1)^2*incrementSum h u s)
    _ hf
  rw [split_inc,split_add _ _ (fun u _ => h u) (incrementSum h) 2 (multiplierConstant/(p-1)^2)] at e
  exact e.trans (add_le_add (absorbed_cost hp hu l hl h hd) le_rfl)

#print axioms ell_average
#print axioms averaged_reduction
end Helson
