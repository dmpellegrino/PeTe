import RosWeightedCopyCoupling
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q E : Type} [Fintype I] [DecidableEq I] [DecidableEq X] [DecidableEq Q]
    [SeminormedAddCommGroup E]

def copyContribution (v : I → X → Q → E) (ω : CopySample I X Q) (i : I) (s : X) : E :=
  v i ((ω.1 i).symm s) (ω.2 (i,(ω.1 i).symm s))

def copyRow (v : I → X → Q → E) (ω : CopySample I X Q) (s : X) : E :=
  ∑ i, copyContribution v ω i s

theorem copyRow_split (v : I → X → Q → E) (ω : CopySample I X Q) (i : I) (s : X) :
    copyRow v ω s = (∑ j ∈ univ.erase i, copyContribution v ω j s) + copyContribution v ω i s := by
  unfold copyRow
  exact (sum_erase_add _ _ (mem_univ i)).symm

theorem copySwap_other (v : I → X → Q → E) (ω : CopySample I X Q)
    (i j : I) (a s t r : X) (c d : Q) (hj : j ≠ i) :
    copyContribution v (copySwap i a s t c d ω) j r = copyContribution v ω j r := by
  simp [copyContribution,copySwap,hj]

theorem copySwap_inverse_position (ω : CopySample I X Q) (i : I)
    (a s t r : X) (c d : Q) :
    ((copySwap i a s t c d ω).1 i).symm r = (ω.1 i).symm (Equiv.swap s t r) := by
  simp [copySwap]

theorem copySwap_outside (v : I → X → Q → E) (ω : CopySample I X Q)
    (i : I) (a s t r : X) (c d : Q) (ha : ω.1 i a = s)
    (hs : r ≠ s) (ht : r ≠ t) :
    copyContribution v (copySwap i a s t c d ω) i r = copyContribution v ω i r := by
  have hpos : (ω.1 i).symm r ≠ a := by
    intro he
    apply hs
    rw [← ha,← he,Equiv.apply_symm_apply]
  unfold copyContribution
  rw [copySwap_inverse_position,Equiv.swap_apply_of_ne_of_ne hs ht]
  simp [copySwap,hpos]

theorem copySwap_displaced_rank (rank : I × X → ℕ) (n : ℕ) (i : I) (a : X)
    (hr : rank (i,a) = n) (x y z : CopySample I X Q)
    (hxy : copyLabel rank n x = copyLabel rank n y)
    (hz : copyLabel rank (n+1) z = copyLabel rank (n+1) x) :
    n ≤ rank (i,(z.1 i).symm (y.1 i a)) := by
  rw [copyLabel_eq_iff] at hxy hz
  let b := (z.1 i).symm (y.1 i a)
  change n ≤ rank (i,b)
  by_contra! hlt
  have h1 := (hz (i,b) (by omega)).1
  have h2 := (hxy (i,b) hlt).1
  change z.1 i b = x.1 i b at h1
  change x.1 i b = y.1 i b at h2
  have h3 : z.1 i b = y.1 i a := (z.1 i).apply_symm_apply _
  have hb : b = a := (y.1 i).injective (h2.symm.trans (h1.symm.trans h3))
  rw [hb,hr] at hlt
  omega

#print axioms copySwap_displaced_rank
#print axioms copySwap_outside
end
end RosWeighted
