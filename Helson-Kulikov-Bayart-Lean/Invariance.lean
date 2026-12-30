import Change

noncomputable section
namespace Helson
open MeasureTheory

def diskDeficit (p : ℝ) (g : ℂ → ℝ) :=
  deficit (bergman p) g (fun z => (1-‖z‖^2)^p) (p/(p-1))

theorem recentered_weight (p : ℝ) (g : ℂ → ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    (1-‖z‖^2)^p * recentered p g w z = (1-‖phi w z‖^2)^p * g (phi w z) := by
  have hn : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [recentered, phi_balance hw hz, Real.mul_rpow (jac_pos hw hz).le hn, mul_comm (jac w z ^ p) ((1-‖z‖^2)^p),
    mul_assoc]

theorem recentered_deficit {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    diskDeficit p (recentered p g w) = diskDeficit p g := by
  unfold diskDeficit deficit
  congr 2
  rw [phi_bergman hp hw (fun z => ent (g z) ((1-‖z‖^2)^p))]
  apply integral_congr_ae
  filter_upwards [disk_ae p] with z hz
  dsimp only [ent, smul_eq_mul]
  rw [mul_comm (recentered p g w z) ((1-‖z‖^2)^p), recentered_weight p g hw hz,
    mul_comm ((1-‖phi w z‖^2)^p), recentered, mul_assoc]

#print axioms recentered_weight
#print axioms recentered_deficit
end Helson
