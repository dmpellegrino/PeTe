import EnergySums
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p s : ℝ}

theorem coord_nonneg (hp : 1 < p) (hs : 0 < s) (i : Fin n) (G : DiskHilbert n p) :
    0 ≤ coordEnergy p s i G := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [← (axis_integral hp hs G i).2]
  exact integral_nonneg fun _ => sq_nonneg _

namespace ClockData
variable (a : ClockData n p)

def innerPart (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :=
  coordCut i (a.inner_meas t) (a.residual hp G i)

def remainderEnergy (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :=
  coordEnergy p (exp (-t)) i (a.innerPart hp G i t)

def kernelEnergy (i : Fin (n+1)) (t : ℝ) :=
  oneEnergy (exp (-t)) (if a.onset i ≤ t then a.B i else cutMap (a.inner_meas t) (a.B i))

def exceptionalMass (i : Fin (n+1)) (t : ℝ) :=
  if a.onset i ≤ t then ‖cutMap (a.bad_meas i t) (a.B i)‖^2 else 0

theorem projected_formula (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :
    ∃ v : DiskHilbert n p, ‖v‖^2 ≤ 2 ∧
      (a.data hp G t i).op hp i G = coordCut i (a.inner_meas t) G +
        (if a.onset i ≤ t then (1:ℝ) else 0) •
        coordSlice hp i (cutMap (a.outside_meas i t) (a.B i)) v := by
  let q := a.data hp G t i
  have h := coordinate_regular hp i q.hs q.ht q.sep q.hd (a.B i) (a.u i)
    (a.small i) G (a.residual hp G i) (by unfold residual; abel)
  exact ⟨_,h.2.2.2.2.1,h.2.1⟩

theorem inner_energy (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :
    coordEnergy p (exp (-t)) i (coordCut i (a.inner_meas t) G) ≤
      2*(a.remainderEnergy hp G i t + oneEnergy (exp (-t)) (cutMap (a.inner_meas t) (a.B i))) := by
  have e : coordCut i (a.inner_meas t) G = a.innerPart hp G i t +
      coordSlice hp i (cutMap (a.inner_meas t) (a.B i)) (a.u i) := by
    unfold innerPart residual
    rw [map_sub,coord_restrict,sub_add_cancel]
  rw [e]
  refine (energy_plus hp (exp_pos _) i _ _).trans ?_
  rw [factor_energy hp (exp_pos _)]
  have hu := a.small i
  have hu2 : ‖a.u i‖^2 ≤ 1 := by nlinarith [norm_nonneg (a.u i)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_of_le_one_right (one_nonneg _ _) hu2)) (by norm_num)

theorem projected_energy (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :
    a.projected hp G i t ≤ 4*a.remainderEnergy hp G i t +
      12*a.kernelEnergy i t + 16*a.exceptionalMass i t := by
  obtain ⟨v,hv,he⟩ := a.projected_formula hp G i t
  have hi := a.inner_energy hp G i t
  unfold projected kernelEnergy exceptionalMass
  rw [he]
  by_cases ht : a.onset i ≤ t
  · rw [if_pos ht,one_smul,if_pos ht,if_pos ht]
    refine (energy_plus hp (exp_pos _) i _ _).trans ?_
    rw [factor_energy hp (exp_pos _)]
    have hk := energy_cut hp (exp_pos (-t)) (a.inner_meas t)
      (fun θ z => by simp [innerSet,depth,radialDepth,turn_norm]) (a.B i)
    have ho := a.outer_energy hp (exp_pos (-t)) i t
    have hm := mul_le_mul_of_nonneg_left hv
      (one_nonneg (exp (-t)) (cutMap (a.outside_meas i t) (a.B i)))
    linarith only [hi,hk,ho,hm]
  · rw [if_neg ht,zero_smul,add_zero,if_neg ht,if_neg ht]
    have hr : 0 ≤ a.remainderEnergy hp G i t := coord_nonneg hp (exp_pos _) i _
    linarith only [hi,hr,one_nonneg (exp (-t)) (cutMap (a.inner_meas t) (a.B i))]

#print axioms projected_energy
end ClockData
end Helson
