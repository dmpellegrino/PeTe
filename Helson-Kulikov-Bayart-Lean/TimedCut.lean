import JointCommutation
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped Classical
variable {n : ℕ} {p : ℝ}

structure ClockData (n : ℕ) (p : ℝ) where
  H : ℝ
  ε : ℝ
  R : ℝ
  g : Fin (n+1) → ℂ → ℝ
  mg : ∀ i, Measurable (g i)
  w : Fin (n+1) → ℂ
  B : Fin (n+1) → OneDisk p
  u : Fin (n+1) → DiskHilbert n p
  small : ∀ i, ‖u i‖ ≤ 1

namespace ClockData
variable (a : ClockData n p)

def start := a.H + log (cutoff a.R)
def onset (i : Fin (n+1)) := max a.start (clock a.H (log (diskK a.w i)))
def exc (i : Fin (n+1)) := escapeSet p (a.g i) (a.w i) (4/a.ε)
def depth (z : ℂ) := clock a.H (radialDepth z)
def outside (i : Fin (n+1)) (t : ℝ) := {z : ℂ | t < a.depth z ∧ z ∉ a.exc i}

theorem depth_meas : Measurable a.depth := by
  unfold depth clock radialDepth
  fun_prop

theorem exc_meas (i : Fin (n+1)) : MeasurableSet (a.exc i) :=
  escape_meas p (a.mg i) (a.w i) _

theorem outside_meas (i : Fin (n+1)) (t : ℝ) : MeasurableSet (a.outside i t) :=
  (measurableSet_lt measurable_const a.depth_meas).inter (a.exc_meas i).compl

variable (hp : 1 < p) (G : DiskHilbert (n+1) p)
def residual (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) :=
  G - coordSlice hp i (a.B i) (a.u i)

def data (hp : 1 < p) (G : DiskHilbert (n+1) p) (t : ℝ) (i : Fin (n+1)) : CutData p where
  S := {z | a.depth z ≤ t}
  T := a.outside i t
  hs := measurableSet_le a.depth_meas measurable_const
  ht := a.outside_meas i t
  sep := Set.disjoint_left.mpr fun _ h k => not_lt.mpr h k.1
  B := a.B i
  ρ := ‖coordCut i (a.outside_meas i t) (a.residual hp G i)‖^2
  hr := sq_nonneg _
  d := if a.onset i ≤ t then 1 else 0
  hd := by split <;> simp

theorem reject_eq (t : ℝ) :
    {y : Fin (n+1) → ℂ | ∀ i, y i ∈ (a.data hp G t i).keep}ᶜ =
      rejected p a.R a.H a.ε a.g a.w t := by
  ext y
  simp only [mem_compl_iff,mem_setOf_eq,not_forall,rejected]
  apply exists_congr
  intro i
  change ¬ (a.depth (y i) ≤ t ∨
    ((t < a.depth (y i) ∧ y i ∉ a.exc i) ∧ (if a.onset i ≤ t then (1:ℝ) else 0) = 1)) ↔
    t < a.depth (y i) ∧ (y i ∈ a.exc i ∨ t < a.onset i)
  by_cases h : a.onset i ≤ t <;> by_cases k : a.depth (y i) ≤ t <;>
    simp [h,k,lt_iff_not_ge]

def loss (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :=
  (a.data hp G t i).d * (a.data hp G t i).ρ

def rejectedMass (G : DiskHilbert (n+1) p) (t : ℝ) :=
  ∫ y in rejected p a.R a.H a.ε a.g a.w t, ‖G y‖^2 ∂bergmanLaw (n+1) p

def projected (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :=
  coordEnergy p (exp (-t)) i ((a.data hp G t i).op hp i G)

theorem timed_tail {d : ℝ} (hd : 0 < d) (t : ℝ) :
    energyTime p G t ≤ (1+d)*(a.rejectedMass G t + 2*∑ i, a.loss hp G i t) +
      (1+d⁻¹)*∑ i, a.projected hp G i t := by
  have h := family_tail_bound hp (exp_pos (-t)) hd (a.data hp G t) G
    (fun i => ⟨a.u i,a.small i,rfl⟩)
  rw [a.reject_eq hp G] at h
  have e (f : Fin (n+1) → ℝ) : ((List.finRange (n+1)).map f).sum = ∑ i, f i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange (n+1))]
    simp
  rw [e] at h
  unfold loss
  rw [Finset.mul_sum]
  simp only [mul_assoc] at h
  exact h

#print axioms timed_tail
end ClockData
end Helson
