import Average60
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def coordEnt61 (p : ℝ) (i : Fin n) (q : (Fin n → ℂ) → ℝ) (x : Fin n → ℂ) :=
  ∫ z, ent (q (Function.update x i z)) (∏ j, diskV p ((Function.update x i z) j)) ∂bergman p

theorem coordEnt61_int (hp : 1 < p) (i : Fin n) {q : (Fin n → ℂ) → ℝ}
    (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) :
    Integrable (coordEnt61 p i q) (bergmanLaw n p) ∧
    jointDeficit p q = -(∫ x, coordEnt61 p i q x ∂bergmanLaw n p) - n*(p/(p-1)) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have hi := joint_ent_integrable hp cq hq
  have ht := put_preserving hp i
  have he := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable (fun y => ent (q y) (∏ j, diskV p (y j)))
      (Measure.map (putCoord i) ((bergmanLaw n p).prod (bergman p))) by
      rw [ht.map_eq]; exact hi.aestronglyMeasurable)
  rw [ht.map_eq] at he
  have h := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  refine ⟨h.integral_prod_left,?_⟩
  unfold jointDeficit deficit
  exact congrArg (fun r : ℝ => -r - n*(p/(p-1))) (he.trans (integral_prod _ h))

theorem fiber61 (hp : 1 < p) (i : Fin n) (q : (Fin n → ℂ) → ℝ)
    (x : Fin n → ℂ) (hx : ∀ j, ‖x j‖ < 1)
    (a : ℝ) (g : ℂ → ℝ) (cg : Continuous g) (ng : ∀ z, 0 ≤ g z)
    (mg : ∫ z, g z ∂bergman p = 1)
    (he : ∀ᵐ z ∂bergman p, q (Function.update x i z) = a*g z) :
    coordEnt61 p i q x = ent a (∏ j ∈ univ.erase i, diskV p (x j)) +
      a * ∫ z, ent (g z) (diskV p z) ∂bergman p := by
  letI := bergman_probability hp
  have hv : ∀ᵐ z ∂bergman p, 0 < diskV p z := by
    filter_upwards [disk_interior hp] with z hz using diskV_pos p hz
  have hi := ent_integrable cg.measurable ng (disk_bdd hp cg) (disk_log_integrable hp) hv
  have hpos : 0 < ∏ j ∈ univ.erase i, diskV p (x j) :=
    prod_pos fun j _ => diskV_pos p (hx j)
  refine Eq.trans ?_ (ent_fiber_ae a _ g (diskV p) hpos.ne' (hv.mono fun _ h => h.ne')
    (disk_cont_integrable hp cg.continuousOn) mg hi)
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem increment61 (hp : 1 < p) (i : Fin n) {a b : (Fin n → ℂ) → ℝ}
    (ca : Continuous a) (na : ∀ x, 0 ≤ a x) (cb : Continuous b) (nb : ∀ x, 0 ≤ b x)
    (ha : ∀ x z, a (Function.update x i z) = a x)
    (g : (Fin n → ℂ) → ℂ → ℝ) (cg : ∀ x, Continuous (g x)) (ng : ∀ x z, 0 ≤ g x z)
    (mg : ∀ x, ∫ z, g x z ∂bergman p = 1)
    (he : ∀ x, ∀ᵐ z ∂bergman p, b (Function.update x i z) = a x*g x z) :
    Integrable (fun x => a x * diskDeficit p (g x)) (bergmanLaw n p) ∧
    jointDeficit p b - jointDeficit p a =
      ∫ x, a x * diskDeficit p (g x) ∂bergmanLaw n p := by
  letI := bergman_probability hp
  obtain ⟨ia,ea⟩ := coordEnt61_int hp i ca na
  obtain ⟨ib,eb⟩ := coordEnt61_int hp i cb nb
  have e : coordEnt61 p i a - coordEnt61 p i b =ᵐ[bergmanLaw n p]
      fun x => a x * diskDeficit p (g x) := by
    filter_upwards [interior_ae n hp] with x hx
    have f := fiber61 hp i a x hx (a x) (fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by simp) (by simp [ha])
    have k := fiber61 hp i b x hx (a x) (g x) (cg x) (ng x) (mg x) (he x)
    simp only [ent,one_mul,disk_log_value hp] at f
    rw [Pi.sub_apply,f,k]
    unfold diskDeficit deficit ent diskV
    ring
  refine ⟨(ia.sub ib).congr e,?_⟩
  rw [eb,ea,← integral_congr_ae e]
  simp only [Pi.sub_apply,integral_sub ia ib]
  ring

#print axioms increment61
end Helson
