import LPChunks.PairedColumnData
import LPChunks.LayerEncoding

open scoped BigOperators

namespace PTHeight
open PTGraphs Finset

noncomputable def columnAtom {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (a : Fin M) (c : ℝ) :
    ProfiledRecord (Fin M) (Fin n) := by
  classical
  exact (fun j => if j ∈ S then c * L.column j a else 0,
    fun k => if k = t then 1 else 0)

noncomputable def columnRootedDictionary {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (i : Fin M) :
    Finset (ProfiledRecord (Fin M) (Fin n)) := by
  classical
  exact ((L.near i).product L.alphabet).image
    (fun z => columnAtom L S t z.1 z.2)

theorem column_atom_profile_nonzero {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (a : Fin M) (c : ℝ) :
    (columnAtom L S t a c).2 ≠ 0 := by
  intro h
  have e := congrFun h t
  simp [columnAtom] at e

theorem column_atom_rooted_mem {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (u D : ℝ)
    (hL : L.Valid u D) (hS : S ⊆ L.labels)
    (a : Fin M) (ha : a ∈ L.labels) (c : ℝ) (hc : c ∈ L.alphabet)
    (i : Fin M) (hi : (columnAtom L S t a c).1 i ≠ 0) :
    columnAtom L S t a c ∈ columnRootedDictionary L S t i := by
  classical
  have hiS : i ∈ S := by
    by_contra hn
    exact hi (by simp [columnAtom, hn])
  have hnear : i ∈ L.near a := by
    by_contra hn
    have hz := hL.2.2.2 a ha i (hS hiS) hn
    exact hi (by simp [columnAtom, hz])
  have ha' : a ∈ L.near i := (hL.2.2.1 a ha i (hS hiS)).mp hnear
  unfold columnRootedDictionary
  exact Finset.mem_image.mpr ⟨(a,c), Finset.mem_product.mpr ⟨ha',hc⟩, rfl⟩

theorem column_rooted_card {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (i : Fin M) :
    (columnRootedDictionary L S t i).card ≤
      (L.near i).card * L.alphabet.card := by
  classical
  unfold columnRootedDictionary
  calc
    _ ≤ ((L.near i).product L.alphabet).card := Finset.card_image_le
    _ = _ := by simp

theorem column_atom_cost {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (a : Fin M) (c : ℝ)
    (w : Fin n → ℝ) : layerCost w (columnAtom L S t a c).2 = w t := by
  classical
  unfold layerCost
  rw [Finset.sum_eq_single t]
  · simp [columnAtom]
  · intro k _ hk
    simp [columnAtom, hk]
  · simp

theorem column_rooted_mass {M n : ℕ} (L : ColumnLayer M)
    (S : Finset (Fin M)) (t : Fin n) (i : Fin M) (w : Fin n → ℝ)
    (h : ((L.near i).card : ℝ) * (L.alphabet.card : ℝ) ≤ Real.exp (w t)) :
    ∑ r ∈ columnRootedDictionary L S t i, Real.exp (-layerCost w r.2) ≤ 1 := by
  classical
  have hc : ((columnRootedDictionary L S t i).card : ℝ) ≤
      ((L.near i).card : ℝ) * (L.alphabet.card : ℝ) := by
    exact_mod_cast column_rooted_card L S t i
  calc
    _ = ∑ _r ∈ columnRootedDictionary L S t i, Real.exp (-w t) := by
      apply Finset.sum_congr rfl
      intro r hr
      unfold columnRootedDictionary at hr
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
      rw [column_atom_cost]
    _ = ((columnRootedDictionary L S t i).card : ℝ) * Real.exp (-w t) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (w t) * Real.exp (-w t) :=
      mul_le_mul_of_nonneg_right (hc.trans h) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

#print axioms column_atom_profile_nonzero
#print axioms column_atom_rooted_mem
#print axioms column_rooted_card
#print axioms column_atom_cost
#print axioms column_rooted_mass

end PTHeight

