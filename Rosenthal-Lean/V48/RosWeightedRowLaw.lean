import RosWeightedPhaseVariance
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q]

def rowDraw (s : X) (ω : RowSample I X Q) : I → X × Q :=
  fun i => (ω.1 i s,ω.2 (i,s))

def rowDrawSwap (s : X) (a b : I → X × Q) (ω : RowSample I X Q) : RowSample I X Q :=
  (fun i => (ω.1 i).trans (Equiv.swap (a i).1 (b i).1),
    fun t => if t.2=s then Equiv.swap (a t.1).2 (b t.1).2 (ω.2 t) else ω.2 t)

theorem rowDrawSwap_involutive (s : X) (a b : I → X × Q) :
    Function.Involutive (rowDrawSwap s a b) := by
  intro ω
  apply Prod.ext
  · funext i; ext x; simp [rowDrawSwap]
  · funext t; by_cases h : t.2=s <;> simp [rowDrawSwap,h]

def rowDrawEquiv (s : X) (a b : I → X × Q) : RowSample I X Q ≃ RowSample I X Q :=
  (rowDrawSwap_involutive s a b).toPerm _

theorem rowDrawSwap_apply (s : X) (a b : I → X × Q) (ω : RowSample I X Q)
    (h : rowDraw s ω = a) : rowDraw s (rowDrawSwap s a b ω) = b := by
  funext i
  have hi := congrFun h i
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  change ω.1 i s = (a i).1 at h1
  change ω.2 (i,s) = (a i).2 at h2
  simp [rowDraw,rowDrawSwap,h1,h2]

theorem rowDrawSwap_reverse (s : X) (a b : I → X × Q) :
    rowDrawSwap s a b = rowDrawSwap s b a := by
  funext ω
  simp only [rowDrawSwap,Equiv.swap_comm (a _).1 (b _).1,Equiv.swap_comm (a _).2 (b _).2]

theorem rowDraw_fiber_card (s : X) (a b : I → X × Q) :
    (univ.filter fun ω => rowDraw s ω = a).card =
      (univ.filter fun ω => rowDraw s ω = b).card := by
  classical
  let e := rowDrawEquiv s a b
  have hmap : (univ.filter fun ω => rowDraw s ω = a).map e.toEmbedding =
      univ.filter (fun ω => rowDraw s ω = b) := by
    ext z
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact rowDrawSwap_apply s a b w hw
    · intro hz
      refine ⟨e z,?_,?_⟩
      · change rowDraw s (rowDrawSwap s a b z) = a
        rw [rowDrawSwap_reverse s a b]
        exact rowDrawSwap_apply s b a z hz
      · exact rowDrawSwap_involutive s a b z
  rw [← hmap,card_map]

theorem rowDraw_surjective (s : X) : Function.Surjective (rowDraw (I := I) (Q := Q) s) := by
  intro a
  let ω : RowSample I X Q := (fun i => Equiv.swap s (a i).1,fun t => (a t.1).2)
  exact ⟨ω,by funext i; simp [rowDraw,ω]⟩

#print axioms rowDraw_fiber_card
#print axioms rowDraw_surjective
end
end RosWeighted
