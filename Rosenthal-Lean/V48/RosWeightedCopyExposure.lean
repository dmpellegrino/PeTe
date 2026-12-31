import RosWeightedConcentrationBudget
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q : Type} [DecidableEq I] [DecidableEq X] [DecidableEq Q]

abbrev CopySample (I X Q : Type) := (I → Equiv.Perm X) × (I × X → Q)

def copyLabel (rank : I × X → ℕ) (n : ℕ) (ω : CopySample I X Q) :
    I × X → Option (X × Q) :=
  fun u => if rank u < n then some (ω.1 u.1 u.2,ω.2 u) else none

theorem copyLabel_eq_iff (rank : I × X → ℕ) (n : ℕ) (x y : CopySample I X Q) :
    copyLabel rank n x = copyLabel rank n y ↔
      ∀ u, rank u < n → x.1 u.1 u.2 = y.1 u.1 u.2 ∧ x.2 u = y.2 u := by
  constructor
  · intro h u hu
    have hv := congrFun h u
    simpa [copyLabel,hu] using hv
  · intro h
    funext u
    by_cases hu : rank u < n
    · obtain ⟨h1,h2⟩ := h u hu
      simp [copyLabel,hu,h1,h2]
    · simp [copyLabel,hu]

theorem copyLabel_zero (rank : I × X → ℕ) (x y : CopySample I X Q) :
    copyLabel rank 0 x = copyLabel rank 0 y := by
  funext u; simp [copyLabel]

theorem copyLabel_refines (rank : I × X → ℕ) (n : ℕ) (x y : CopySample I X Q)
    (h : copyLabel rank (n+1) x = copyLabel rank (n+1) y) :
    copyLabel rank n x = copyLabel rank n y := by
  rw [copyLabel_eq_iff] at h ⊢
  exact fun u hu => h u (by omega)

theorem copyLabel_injective (rank : I × X → ℕ) (N : ℕ) (hN : ∀ u, rank u < N) :
    Function.Injective (copyLabel (Q := Q) rank N) := by
  intro x y h
  rw [copyLabel_eq_iff] at h
  apply Prod.ext
  · funext i; ext a
    exact (h (i,a) (hN (i,a))).1
  · funext u
    exact (h u (hN u)).2

def copySwap (i : I) (a s t : X) (c d : Q) (ω : CopySample I X Q) : CopySample I X Q :=
  (fun j => if j=i then (ω.1 j).trans (Equiv.swap s t) else ω.1 j,
   fun u => if u=(i,a) then Equiv.swap c d (ω.2 u) else ω.2 u)

theorem copySwap_involutive (i : I) (a s t : X) (c d : Q) :
    Function.Involutive (copySwap i a s t c d) := by
  intro ω
  apply Prod.ext
  · funext j; ext b
    by_cases hj : j=i <;> simp [copySwap,hj]
  · funext u
    by_cases hu : u=(i,a) <;> simp [copySwap,hu]

def copySwapEquiv (i : I) (a s t : X) (c d : Q) : CopySample I X Q ≃ CopySample I X Q :=
  (copySwap_involutive i a s t c d).toPerm _

#print axioms copyLabel_injective
#print axioms copySwapEquiv
end
end RosWeighted
