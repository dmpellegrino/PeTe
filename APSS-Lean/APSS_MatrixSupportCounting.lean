module
public import APSS_ConnectedCounting
public import APSS_GaussianNetBridge
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public section
open scoped BigOperators
namespace APSS
set_option maxHeartbeats 800000

@[expose] noncomputable def rowSupport {m n : ℕ} (B : Fin m → Fin n → ℝ) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => B i j ≠ 0

@[expose] noncomputable def columnSupport {m n : ℕ} (B : Fin m → Fin n → ℝ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => B i j ≠ 0

/-- Adjacency is sharing a nonzero row; self adjacency is harmless. -/
@[expose] noncomputable def columnNeighbors {m n : ℕ} (B : Fin m → Fin n → ℝ) (j : Fin n) : Finset (Fin n) :=
  (columnSupport B j).biUnion (rowSupport B)

theorem columnNeighbors_symm {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (j k : Fin n) (h : k ∈ columnNeighbors B j) : j ∈ columnNeighbors B k := by
  obtain ⟨i,hi,hk⟩ := Finset.mem_biUnion.mp h
  unfold columnNeighbors
  exact Finset.mem_biUnion.mpr ⟨i, by simpa [rowSupport,columnSupport] using hk,
    by simpa [rowSupport,columnSupport] using hi⟩

theorem columnNeighbors_card {m n : ℕ} (B : Fin m → Fin n → ℝ) (j : Fin n)
    {C R : ℝ} (hC : ((columnSupport B j).card : ℝ) ≤ C)
    (hR : ∀ i, ((rowSupport B i).card : ℝ) ≤ R) (hR0 : 0 ≤ R) :
    ((columnNeighbors B j).card : ℝ) ≤ C*R := by
  unfold columnNeighbors
  calc
    _ ≤ ∑ i ∈ columnSupport B j, ((rowSupport B i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := columnSupport B j) (t := rowSupport B)
    _ ≤ ∑ _i ∈ columnSupport B j, R := Finset.sum_le_sum fun i _ => hR i
    _ = ((columnSupport B j).card : ℝ)*R := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hR0

/-- Each same-side neighborhood has at most exp(4tu) elements in a band. -/
theorem band_columnNeighbors_card {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {q t u : ℝ} (hq : 0 < q) (hqt : q ≤ t) (hu : 0 ≤ u)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hr : ∀ i, ∑ j, |B i j|^t ≤ 1) (hc : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (j : Fin n) : ((columnNeighbors B j).card : ℝ) ≤ Real.exp (4*t*u) := by
  have ht := hq.trans_le hqt
  have HR (i : Fin m) : ((rowSupport B i).card : ℝ) ≤ Real.exp (2*t*u) :=
    dyadic_nonzero_card (B i) t u ht (hband i) (hr i)
  have HC : ((columnSupport B j).card : ℝ) ≤ Real.exp (2*q*u) :=
    dyadic_nonzero_card (fun i => B i j) q u hq (fun i => hband i j) (hc j)
  have HC' : ((columnSupport B j).card : ℝ) ≤ Real.exp (2*t*u) :=
    HC.trans (Real.exp_le_exp.mpr (by gcongr))
  have H := columnNeighbors_card B j HC' HR (Real.exp_pos _).le
  rwa [← Real.exp_add, show 2*t*u+2*t*u=4*t*u by ring] at H

theorem band_rowNeighbors_card {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {q t u : ℝ} (hq : 0 < q) (hqt : q ≤ t) (hu : 0 ≤ u)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hr : ∀ i, ∑ j, |B i j|^t ≤ 1) (hc : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (i : Fin m) : ((columnNeighbors (fun j i => B i j) i).card : ℝ) ≤ Real.exp (4*t*u) := by
  have ht := hq.trans_le hqt
  have HR (j : Fin n) : ((rowSupport (fun j i => B i j) j).card : ℝ) ≤ Real.exp (2*t*u) :=
    (dyadic_nonzero_card (fun i => B i j) q u hq (fun i => hband i j) (hc j)).trans
      (Real.exp_le_exp.mpr (by gcongr))
  have HC : ((columnSupport (fun j i => B i j) i).card : ℝ) ≤ Real.exp (2*t*u) :=
    dyadic_nonzero_card (B i) t u ht (hband i) (hr i)
  have H := columnNeighbors_card (fun j i => B i j) i HC HR (Real.exp_pos _).le
  rwa [← Real.exp_add, show 2*t*u+2*t*u=4*t*u by ring] at H

/-- The tour count, converted to an exponential bound without rounding loss. -/
theorem connectedSets_exp_bound {V : Type*} [DecidableEq V] [Fintype V]
    (N : V → Finset V) {a : ℝ} (ha : 0 ≤ a)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hD : ∀ i, ((N i).card : ℝ) ≤ Real.exp a) (h : ℕ) (hh : 0 < h) :
    ((connectedSets N h).card : ℝ) ≤ (Fintype.card V : ℝ)*Real.exp (2*a*(h:ℝ)) := by
  let D := ⌊Real.exp a⌋₊
  have hD' (i : V) : (N i).card ≤ D := Nat.le_floor (hD i)
  have hD'' : (D:ℝ) ≤ Real.exp a := Nat.floor_le (Real.exp_pos _).le
  have H := card_connectedSets_le N D h hsym hD' hh
  calc
    _ ≤ (Fintype.card V : ℝ)*(D:ℝ)^(2*(h-1)) := by exact_mod_cast H
    _ ≤ (Fintype.card V : ℝ)*(Real.exp a)^(2*(h-1)) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hx : ((2*(h-1) : ℕ):ℝ) ≤ 2*(h:ℝ) := by exact_mod_cast (show 2*(h-1) ≤ 2*h by omega)
      nlinarith [mul_le_mul_of_nonneg_right hx ha]

/-- Number of row and column connected sets, with a harmless larger exponential
constant than the cited connected-set estimate in the manuscript. -/
theorem band_connectedSets_count {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {q t u : ℝ} (hq : 0 < q) (hqt : q ≤ t) (hu : 0 ≤ u)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hr : ∀ i, ∑ j, |B i j|^t ≤ 1) (hc : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (h : ℕ) (hh : 0 < h) :
    ((connectedSets (columnNeighbors B) h).card : ℝ) +
      ((connectedSets (columnNeighbors (fun j i => B i j)) h).card : ℝ) ≤
      ((m:ℝ)+(n:ℝ))*Real.exp (8*t*u*(h:ℝ)) := by
  have ht := hq.trans_le hqt
  have ha : 0 ≤ 4*t*u := by positivity
  have Hc := connectedSets_exp_bound (columnNeighbors B) ha (columnNeighbors_symm B)
    (band_columnNeighbors_card B hq hqt hu hband hr hc) h hh
  have Hr := connectedSets_exp_bound (columnNeighbors (fun j i => B i j)) ha
    (columnNeighbors_symm (fun j i => B i j))
    (band_rowNeighbors_card B hq hqt hu hband hr hc) h hh
  simp only [Fintype.card_fin, show 2*(4*t*u)*(h:ℝ)=8*t*u*(h:ℝ) by ring] at Hc Hr
  rw [add_mul]
  linarith

/-- Counting all pairs (support, net point) in the two families, using only
the established dimension-h net bound. -/
theorem band_net_count {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {q t u L C : ℝ} (hq : 0 < q) (hqt : q ≤ t) (hu : 0 ≤ u)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hr : ∀ i, ∑ j, |B i j|^t ≤ 1) (hc : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (h : ℕ) (hh : 0 < h)
    {I : Finset (Fin n) → Type*} {J : Finset (Fin m) → Type*}
    (Nc : ∀ S, Finset (I S)) (Nr : ∀ S, Finset (J S))
    (hNc : ∀ S ∈ connectedSets (columnNeighbors B) h, (Nc S).card ≤ 5^h)
    (hNr : ∀ S ∈ connectedSets (columnNeighbors (fun j i => B i j)) h, (Nr S).card ≤ 5^h)
    (hL : (m:ℝ)+(n:ℝ) ≤ Real.exp L) (hC : Real.log 5 + 8*t*u ≤ C*t*u) :
    (((connectedSets (columnNeighbors B) h).sigma Nc).card : ℝ) +
      (((connectedSets (columnNeighbors (fun j i => B i j)) h).sigma Nr).card : ℝ) ≤
      Real.exp (L+C*t*u*(h:ℝ)) := by
  let Sc := connectedSets (columnNeighbors B) h
  let Sr := connectedSets (columnNeighbors (fun j i => B i j)) h
  have Hc : (Sc.sigma Nc).card ≤ Sc.card * 5^h := by
    rw [Finset.card_sigma]
    exact (Finset.sum_le_sum hNc).trans_eq (by simp [Sc])
  have Hr : (Sr.sigma Nr).card ≤ Sr.card * 5^h := by
    rw [Finset.card_sigma]
    exact (Finset.sum_le_sum hNr).trans_eq (by simp [Sr])
  have H := band_connectedSets_count B hq hqt hu hband hr hc h hh
  change ((Sc.sigma Nc).card : ℝ) + ((Sr.sigma Nr).card : ℝ) ≤ _
  calc
    _ ≤ ((Sc.card:ℝ)+(Sr.card:ℝ))*(5:ℝ)^h := by
      rw [add_mul]
      exact_mod_cast Nat.add_le_add Hc Hr
    _ ≤ (((m:ℝ)+(n:ℝ))*Real.exp (8*t*u*(h:ℝ)))*(5:ℝ)^h :=
      mul_le_mul_of_nonneg_right H (by positivity)
    _ ≤ Real.exp L * Real.exp (8*t*u*(h:ℝ)) * (5:ℝ)^h := by
      gcongr
    _ = Real.exp (L+(Real.log 5+8*t*u)*(h:ℝ)) := by
      rw [show (5:ℝ) = Real.exp (Real.log 5) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [Real.log_exp]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by gcongr)

#print axioms columnNeighbors_symm
#print axioms columnNeighbors_card
#print axioms band_columnNeighbors_card
#print axioms band_rowNeighbors_card
#print axioms connectedSets_exp_bound
#print axioms band_connectedSets_count
#print axioms band_net_count
end APSS
