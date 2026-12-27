import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace PTHeight

structure ColumnLayer (M : ℕ) where
  alphabet : Finset ℝ
  labels : Finset (Fin M)
  near : Fin M → Finset (Fin M)
  column : Fin M → Fin M → ℝ

structure ColumnList (M : ℕ) where
  n : ℕ
  anchor : Fin n → Fin M
  coeff : Fin n → ℝ

def ColumnLayer.Valid (L : ColumnLayer M) (u degree : ℝ) : Prop :=
  (L.alphabet.card:ℝ) ≤ 1+2/u^4 ∧
  (∀ i ∈ L.labels, i ∈ L.near i ∧ L.near i ⊆ L.labels ∧ ((L.near i).card:ℝ) ≤ degree) ∧
  (∀ i ∈ L.labels, ∀ j ∈ L.labels, (j ∈ L.near i ↔ i ∈ L.near j)) ∧
  (∀ i ∈ L.labels, ∀ j ∈ L.labels, j ∉ L.near i → L.column j i = 0)

def ColumnList.Valid (c : ColumnList M) (L : ColumnLayer M) (K : ℝ) : Prop :=
  (∀ k, c.anchor k ∈ L.labels) ∧ (c.n:ℝ) ≤ K ∧ (∀ k, c.coeff k ∈ L.alphabet)

noncomputable def ColumnList.eval (c : ColumnList M) (L : ColumnLayer M) (j : Fin M) :=
  ∑ k, c.coeff k * L.column j (c.anchor k)

noncomputable def stageBudget (J : ℕ) (ω u s R : ℝ) : ℝ :=
  40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*max 2 (s^2/(4*u)))*R

noncomputable def layerRadius (a u : ℝ) (t : ℕ) := u^(a*(t:ℝ))

noncomputable def layerMoment (J : ℕ) (a u ω R : ℝ) : ℕ → ℝ
  | 0 => R
  | t+1 => 4*stageBudget J ω u (layerRadius a u t) (layerMoment J a u ω R t)/u

/-- The evaluation depends only on the entries at the chosen anchors. -/
theorem pcd_eval_congr {M : ℕ} (c : ColumnList M) (L L' : ColumnLayer M)
    (j : Fin M) (h : ∀ k, L.column j (c.anchor k) = L'.column j (c.anchor k)) :
    c.eval L j = c.eval L' j := by
  unfold ColumnList.eval
  exact Finset.sum_congr rfl (fun k _ => congrArg (fun x => c.coeff k * x) (h k))

#print axioms pcd_eval_congr
end PTHeight

