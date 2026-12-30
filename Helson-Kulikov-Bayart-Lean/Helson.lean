import Mathlib
noncomputable section
open Finset Filter Topology
namespace Helson
-- w = a - 1
def b (w : ℝ) (k : ℕ) := ∏ i ∈ range k, (1 + w / ((i : ℝ) + 1))
variable {w : ℝ} {n : ℕ}
def d (w : ℝ) (α : Fin n → ℕ) := ∏ j, b w (α j)

theorem lower (hw : 0 ≤ w) (hu : w ≤ 1) (k : ℕ) :
    ((k : ℝ) + 1)^w ≤ b w k := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have h := rpow_one_add_le_one_add_mul_self
      (s := 1 / ((k : ℝ) + 1)) (by linarith [one_div_pos.mpr hk]) hw hu
    rw [mul_one_div] at h
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 =
        (k + 1 : ℝ) * (1 + 1 / (k + 1 : ℝ)) by field_simp,
        Real.mul_rpow hk.le (by positivity)]
    unfold b at *
    rw [prod_range_succ]
    exact mul_le_mul ih h (by positivity) (le_trans (by positivity) ih)

theorem helson (k : ℕ) : b 1 k = k + (1 : ℝ) := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    unfold b at *
    rw [prod_range_succ, ih, Nat.cast_succ]
    field_simp

theorem upper (hw : 0 ≤ w) (α : Fin n → ℕ) :
    d w α ≤ (1+w)^(∑ j, α j) := by
  rw [← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro j _
    unfold b
    exact prod_nonneg fun i _ => by positivity
  intro j _
  unfold b
  calc
    _ ≤ ∏ _i ∈ range (α j), (1+w) := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      exact add_le_add_left (div_le_self hw (show (1 : ℝ) ≤ (i : ℝ) + 1 by simp)) _
    _ = _ := by simp

theorem squarefree (α : Fin n → ℕ) (h : ∀ j, α j ≤ 1) :
    d w α = (1+w)^(∑ j, α j) := by
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  have hj := h j
  interval_cases α j <;> simp [b]

def M (m : ℝ) (α : Fin n → ℕ) :=
  ∑ j, if (α j : ℝ) ≤ Real.sqrt m then (α j : ℝ) else 0

def V (w m : ℝ) (α : Fin n → ℕ) :=
  (∑ j, (α j : ℝ) * b w (α j)) / m

theorem large (hw : 0 ≤ w) (hu : w ≤ 1) (α : Fin n → ℕ)
    {m : ℝ} (hm : 0 < m) (deg : ∑ j, (α j : ℝ) = m)
    (h : M m α < m / 2) : m^(w/2) / 2 ≤ V w m α := by
  let t := m^(w/2)
  have ht : 0 ≤ t := by unfold t; positivity
  have aux : (m - M m α) * t ≤ ∑ j, (α j : ℝ) * b w (α j) := by
    unfold M
    conv_lhs => lhs; lhs; rw [← deg]
    rw [← sum_sub_distrib, sum_mul]
    apply sum_le_sum
    intro j _
    have hb := lower hw hu (α j)
    split_ifs with hj
    · simp only [sub_self, zero_mul]
      exact mul_nonneg (by positivity) (le_trans (by positivity) hb)
    rw [sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ hb
    unfold t
    rw [show w/2 = (1/2 : ℝ)*w by ring, Real.rpow_mul hm.le, ← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (by linarith) hw
  unfold V
  apply (le_div_iff₀ hm).mpr
  apply le_trans _ aux
  change t / 2 * m ≤ _
  nlinarith [mul_nonneg (show 0 ≤ m / 2 - M m α by linarith) ht]

theorem kwapien_limit (m : ℕ) :
    Tendsto (fun N : ℕ => (m.factorial : ℝ) *
      ∏ j ∈ range m, (1 - (j : ℝ) / N)) atTop (𝓝 (m.factorial : ℝ)) := by
  have h : ∀ j ∈ range m, Tendsto (fun N : ℕ => 1 - (j : ℝ) / N)
      atTop (𝓝 (1 : ℝ)) := by
    intro j _
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (j : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  simpa using (tendsto_finset_prod (range m) h).const_mul (m.factorial : ℝ)

theorem error_bound (hw : 0 < w) (hu : w ≤ 1) :
    w * Real.log (Real.exp 2 / w) ≤ 2 := by
  rw [Real.log_div (by positivity) hw.ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hw)
  rw [Real.log_inv] at h
  nlinarith [mul_le_mul_of_nonneg_left h hw.le, mul_inv_cancel₀ hw.ne']

theorem small_weight {m W C : ℝ} (hm : 0 < m) (hW : 0 < W)
    (hc : 0 ≤ C) (hw : 0 < w) (hu : w ≤ 1)
    (h : w / 2 * Real.log m - C * (w * Real.log (Real.exp 2 / w)) ≤ Real.log W) :
    Real.exp (-2*C) * m^(w/2) ≤ W := by
  rw [Real.rpow_def_of_pos hm, ← Real.exp_add, ← Real.le_log_iff_exp_le hW]
  nlinarith [mul_le_mul_of_nonneg_left (error_bound hw hu) hc]

-- Combine the two weighted estimates on an arbitrary finite support.
theorem combine {ι : Type*} (s : Finset ι) (x v u : ι → ℝ)
    {A B t : ℝ} (ht : 0 < t) (hx : ∀ i ∈ s, 0 ≤ x i)
    (cover : ∀ i ∈ s, t ≤ v i + u i)
    (hv : ∑ i ∈ s, v i * x i ≤ A) (hu : ∑ i ∈ s, u i * x i ≤ B) :
    ∑ i ∈ s, x i ≤ (A+B)/t := by
  rw [le_div_iff₀ ht, sum_mul]
  apply le_trans _ (add_le_add hv hu)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← add_mul, mul_comm (x i)]
  exact mul_le_mul_of_nonneg_right (cover i hi) (hx i hi)

#print axioms lower
#print axioms helson
#print axioms upper
#print axioms squarefree
#print axioms large
#print axioms kwapien_limit
#print axioms error_bound
#print axioms small_weight
#print axioms combine

theorem reduction {m C A B : ℝ} (hm : 0 < m) (hw : 0 < w) (hu : w ≤ 1)
    (hc : 0 ≤ C) (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ)
    (W : (Fin n → ℕ) → ℝ) (hW : ∀ α ∈ s, 0 < W α)
    (deg : ∀ α ∈ s, ∑ j, (α j : ℝ) = m)
    (hlog : ∀ α ∈ s, m/2 ≤ M m α →
      w / 2 * Real.log m - C * (w * Real.log (Real.exp 2 / w)) ≤ Real.log (W α))
    (hv : ∑ α ∈ s, V w m α * (‖c α‖^2 / d w α) ≤ A)
    (hp : ∑ α ∈ s, W α * (‖c α‖^2 / d w α) ≤ B) :
    ∑ α ∈ s, ‖c α‖^2 / d w α ≤
      (A+B) / (min (1/2 : ℝ) (Real.exp (-2*C)) * m^(w/2)) := by
  have hb (k : ℕ) : 0 ≤ b w k := le_trans (by positivity) (lower hw.le hu k)
  apply combine s _ (V w m) W (by positivity) _ _ hv hp
  · intro α _
    exact div_nonneg (sq_nonneg _) (prod_nonneg fun j _ => hb _)
  intro α hα
  rcases lt_or_ge (M m α) (m/2) with h|h
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [one_div, inv_mul_eq_div]
    exact le_trans (large hw.le hu α hm (deg α hα) h) (le_add_of_nonneg_right (hW α hα).le)
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  apply le_trans (small_weight hm (hW α hα) hc hw hu (hlog α hα h))
  apply le_add_of_nonneg_left
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (by positivity) (hb _)) hm.le

#print axioms reduction
end Helson

namespace Helson
-- Each entry is included independently with probability q.
def avg (q : ℝ) : List ℝ → (ℝ → ℝ) → ℝ
  | [], f => f 0
  | a :: l, f => (1-q) * avg q l f + q * avg q l (fun y => f (a+y))

variable {q s : ℝ}

theorem avg_affine (q A B : ℝ) (l : List ℝ) (f : ℝ → ℝ) :
    avg q l (fun y => A + B * f y) = A + B * avg q l f := by
  induction l generalizing f with
  | nil => simp [avg]
  | cons a l ih =>
    rw [avg, ih, ih (fun y => f (a+y)), avg]
    ring

theorem second (hq : 0 ≤ q) (hu : q ≤ 1) (l : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ s) (z : ℝ) :
    avg q l (fun y => (z + y - q*l.sum)^2) ≤ z^2 + q*l.sum*s := by
  induction l generalizing z with
    | nil => simp [avg]
    | cons a l ih =>
      obtain ⟨ha,hs⟩ := hl a (by simp)
      have ht : ∀ x ∈ l, 0 ≤ x ∧ x ≤ s := fun x hx => hl x (by simp [hx])
      rw [avg, List.sum_cons]
      have h1 := mul_le_mul_of_nonneg_left (ih ht (z-q*a)) (sub_nonneg.mpr hu)
      have h2 := mul_le_mul_of_nonneg_left (ih ht (z+a-q*a)) hq
      simp_rw [show ∀ y : ℝ, z + y - q*(a+l.sum) = z-q*a+y-q*l.sum by intro; ring,
        show ∀ y : ℝ, z-q*a+(a+y)-q*l.sum = z+a-q*a+y-q*l.sum by intro; ring]
      apply le_trans (add_le_add h1 h2)
      nlinarith [mul_nonneg hq (mul_nonneg ha (sub_nonneg.mpr hs)), sq_nonneg (q*a)]

theorem truncate_avg (hq : 0 ≤ q) (hu : q ≤ 1) (s : ℝ) (l : List ℝ)
    (hl : ∀ a ∈ l, 0 ≤ a) (f g : ℝ → ℝ)
    (h : ∀ y x : ℝ, 0 ≤ y → y ≤ x → f y ≤ g x) :
    avg q (l.map (fun a => if a ≤ s then a else 0)) f ≤ avg q l g := by
  induction l generalizing f g with
  | nil => exact h 0 0 le_rfl le_rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ l, 0 ≤ x := fun x hx => hl x (by simp [hx])
    rw [List.map_cons, avg, avg]
    apply add_le_add (mul_le_mul_of_nonneg_left (ih ht f g h) (sub_nonneg.mpr hu))
    apply mul_le_mul_of_nonneg_left _ hq
    apply ih ht
    intro y x hy hyx
    apply h
    · split <;> linarith
    · split <;> linarith

theorem log_minorant (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    {u : ℝ} (hm : q*s^2/2 ≤ u) (y x : ℝ) (hy : 0 ≤ y) (hx : y ≤ x) :
    2 * Real.log (q*s/16) + 1 + (-(1/(u*s))) * (0+y-u)^2 ≤ Real.log (1+x) := by
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hm
  have ht : 0 < q*s/16 := by positivity
  rw [zero_add, neg_mul, one_div, inv_mul_eq_div]
  rcases le_total y (u/2) with h|h
  · have he : q*s/8 ≤ (y-u)^2/(u*s) := by
      apply (le_div_iff₀ (by positivity : 0 < u*s)).mpr
      have h1 := mul_le_mul_of_nonneg_left hm hp.le
      nlinarith [mul_nonneg (show 0 ≤ u/2-y by linarith) hp.le, sq_nonneg (y-u/2)]
    linarith [Real.log_le_sub_one_of_pos ht, Real.log_nonneg (show 1 ≤ 1+x by linarith)]
  have h1 : (q*s/16)^2 * 4 ≤ 1+x := by
    nlinarith [mul_nonneg (show 0 ≤ q-q^2 by nlinarith) (sq_nonneg s)]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h3
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h2
  norm_num at h2 h3
  linarith [show 0 ≤ (y-u)^2/(u*s) by positivity]

theorem log_avg (hq : 0 < q) (hu : q ≤ 1) (hs : 0 < s)
    (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a)
    (hm : s^2/2 ≤ (l.map (fun a => if a ≤ s then a else 0)).sum) :
    2 * Real.log (q*s/16) ≤ avg q l (fun x => Real.log (1+x)) := by
  let r := l.map (fun a => if a ≤ s then a else 0)
  have hr : ∀ a ∈ r, 0 ≤ a ∧ a ≤ s := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    split <;> simp_all [hs.le]
  let u := q*r.sum
  have hm' : q*s^2/2 ≤ u := by
    change s^2/2 ≤ r.sum at hm
    unfold u
    nlinarith
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hm'
  apply le_trans _ (truncate_avg hq.le hu s l hl _ _ (log_minorant hq hu hs hm'))
  rw [avg_affine q _ _ _ (fun y => (0+y-u)^2)]
  have hv : avg q r (fun y => (0+y-u)^2) ≤ u*s := by
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_add, u] using second hq.le hu r hr 0
  rw [neg_mul, one_div, inv_mul_eq_div]
  linarith [(div_le_one (by positivity : 0 < u*s)).mpr hv]

variable {n : ℕ}

def ell (q : ℝ) (α : Fin n → ℕ) :=
  avg q (List.ofFn (fun j => (α j : ℝ))) (fun x => Real.log (1+x))

theorem ell_lower (hq : 0 < q) (hu : q ≤ 1) {m : ℝ} (hm : 0 < m)
    (α : Fin n → ℕ) (h : m/2 ≤ M m α) :
    Real.log m + 2 * Real.log (q/16) ≤ ell q α := by
  have he : Real.log m + 2 * Real.log (q/16) =
      2 * Real.log (q * Real.sqrt m / 16) := by
    rw [show q * Real.sqrt m / 16 = q/16 * Real.sqrt m by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt hm.le]
    ring
  rw [he]
  apply log_avg hq hu (Real.sqrt_pos.mpr hm)
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    positivity
  · rw [Real.sq_sqrt hm.le, List.map_ofFn, List.sum_ofFn]
    exact h

theorem avg_continuous (l : List ℝ) (f : ℝ → ℝ) :
    Continuous (fun p => avg p l f) := by
  induction l generalizing f with
  | nil => exact continuous_const
  | cons a l ih =>
    simp only [avg]
    exact ((continuous_const.sub continuous_id).mul (ih f)).add
      (continuous_id.mul (ih (fun y => f (a+y))))

theorem ell_zero (α : Fin n → ℕ) : ell 0 α = 0 := by
  have h (l : List ℝ) : avg 0 l (fun x => Real.log (1+x)) = 0 := by
    induction l with
    | nil => simp [avg]
    | cons a l ih => simp [avg, ih]
  exact h _

#print axioms avg_affine
#print axioms second
#print axioms truncate_avg
#print axioms log_minorant
#print axioms log_avg
#print axioms ell_lower
#print axioms avg_continuous
#print axioms ell_zero
end Helson

namespace Helson
open MeasureTheory intervalIntegral
variable {w c m : ℝ} {n : ℕ}
-- p₀ = 2/(1+w)
def density (w p : ℝ) := ((1+w)/2) / p^2
def W (w c : ℝ) (α : Fin n → ℕ) :=
  Real.exp (∫ p in (1:ℝ)..1+w, density w p * ell (c*(p-1)^2) α)

theorem density_cont (hw : 0 < w) :
    ContinuousOn (density w) (Set.uIcc 1 (1+w)) := by
  rw [Set.uIcc_of_le (by linarith : 1 ≤ 1+w)]
  exact continuousOn_const.div (continuous_id.pow 2).continuousOn
    (fun p hp => pow_ne_zero _ (show p ≠ 0 by linarith [hp.1]))

theorem density_mass (hw : 0 < w) :
    (∫ p in (1:ℝ)..1+w, density w p) = w/2 := by
  have hd : ∀ p ∈ Set.uIcc (1:ℝ) (1+w),
      HasDerivAt (fun x : ℝ => (-((1+w)/2))/x) (density w p) p := by
    intro p hp
    rw [Set.uIcc_of_le (by linarith : 1 ≤ 1+w)] at hp
    have hn : p ≠ 0 := by linarith [hp.1]
    simpa [density] using (hasDerivAt_const p (-((1+w)/2))).div (hasDerivAt_id' p) hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((density_cont hw).intervalIntegrable)]
  field_simp
  ring

theorem ell_density (hw : w ≤ 1) (hc : 0 < c) (hcu : c ≤ 1)
    (hm : 0 < m) (α : Fin n → ℕ) (h : m/2 ≤ M m α)
    (p : ℝ) (hp : p ∈ Set.Ioo 1 (1+w)) :
    density w p * Real.log m + 2 * Real.log (c/16) + 4 * Real.log (p-1) ≤
      density w p * ell (c*(p-1)^2) α := by
  have ht : 0 < p-1 := by linarith [hp.1]
  have hu : p-1 ≤ 1 := by linarith [hp.2]
  have hq : c*(p-1)^2 ≤ 1 := mul_le_one₀ hcu (sq_nonneg _) (by nlinarith)
  have hpos : 0 < w := by linarith [hp.1,hp.2]
  have hd : 0 ≤ density w p := by unfold density; positivity
  have hd' : density w p ≤ 1 := by
    unfold density
    apply (div_le_iff₀ (by nlinarith : 0 < p^2)).mpr
    nlinarith
  have hl := ell_lower (by positivity) hq hm α h
  have he : Real.log (c*(p-1)^2/16) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith)
  have hb := mul_le_mul_of_nonneg_left hl hd
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd') he
  have eq : Real.log (c*(p-1)^2/16) = Real.log (c/16) + 2 * Real.log (p-1) := by
    rw [show c*(p-1)^2/16 = c/16*(p-1)^2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  linarith

def loss (c : ℝ) := 4 - 2 * Real.log (c/16)

theorem W_log (hw : 0 < w) (hu : w ≤ 1) (hc : 0 < c) (hcu : c ≤ 1)
    (hm : 0 < m) (α : Fin n → ℕ) (h : m/2 ≤ M m α) :
    w/2 * Real.log m - loss c * (w * Real.log (Real.exp 2 / w)) ≤ Real.log (W w c α) := by
  have hi : IntervalIntegrable (fun p : ℝ => Real.log (p-1)) volume 1 (1+w) := by
    simpa [add_comm] using (intervalIntegrable_log' (a := 0) (b := w)).comp_sub_right 1
  have he : Continuous (fun p : ℝ => ell (c*(p-1)^2) α) :=
    (avg_continuous _ _).comp (show Continuous (fun p : ℝ => c*(p-1)^2) by fun_prop)
  have hg := ((density_cont hw).mul he.continuousOn).intervalIntegrable
      (μ := volume)
  have ha := ((density_cont hw).intervalIntegrable (μ := volume)).mul_const (Real.log m)
  have hb : IntervalIntegrable (fun _ : ℝ => 2 * Real.log (c/16)) volume 1 (1+w) :=
    intervalIntegrable_const
  have hj := hi.const_mul 4
  unfold W
  rw [Real.log_exp]
  apply le_trans _ (intervalIntegral.integral_mono_on_of_le_Ioo
    (by linarith : 1 ≤ 1+w) ((ha.add hb).add hj) hg (ell_density hu hc hcu hm α h))
  rw [intervalIntegral.integral_add (ha.add hb) hj, intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_mul_const, density_mass hw, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right Real.log 1, sub_self, add_sub_cancel_left,
    integral_log_from_zero, Real.log_div (by positivity) hw.ne', Real.log_exp]
  have hn := Real.log_nonpos (by positivity : 0 ≤ c/16) (by linarith)
  have hn' := Real.log_nonpos hw.le hu
  unfold loss
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hw.le hn,
    mul_nonneg hw.le (mul_nonneg_of_nonpos_of_nonpos hn hn')]

theorem loss_nonneg (hc : 0 < c) (hcu : c ≤ 1) : 0 ≤ loss c := by
  unfold loss
  linarith [Real.log_nonpos (by positivity : 0 ≤ c/16) (by linarith)]

theorem W_lower (hw : 0 < w) (hu : w ≤ 1) (hc : 0 < c) (hcu : c ≤ 1)
    (hm : 0 < m) (α : Fin n → ℕ) (h : m/2 ≤ M m α) :
    Real.exp (-2 * loss c) * m^(w/2) ≤ W w c α :=
  small_weight hm (Real.exp_pos _) (loss_nonneg hc hcu) hw hu (W_log hw hu hc hcu hm α h)

theorem weighted_reduction {A B : ℝ} (hm : 0 < m) (hw : 0 < w) (hu : w ≤ 1)
    (hc : 0 < c) (hcu : c ≤ 1) (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    (deg : ∀ α ∈ s, ∑ j, (α j : ℝ) = m)
    (hv : ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) ≤ A)
    (hp : ∑ α ∈ s, W w c α * (‖a α‖^2 / d w α) ≤ B) :
    ∑ α ∈ s, ‖a α‖^2 / d w α ≤
      (A+B) / (min (1/2 : ℝ) (Real.exp (-2*loss c)) * m^(w/2)) :=
  reduction hm hw hu (loss_nonneg hc hcu) s a (W w c) (fun _ _ => Real.exp_pos _)
    deg (fun α _ h => W_log hw hu hc hcu hm α h) hv hp

#print axioms density_cont
#print axioms density_mass
#print axioms ell_density
#print axioms W_log
#print axioms loss_nonneg
#print axioms W_lower
#print axioms weighted_reduction
end Helson

namespace Helson
open MeasureTheory
variable {n : ℕ} {w m : ℝ}

theorem recover_index (j : Fin n) (α β : Fin n → ℕ)
    (deg : ∑ i, α i = ∑ i, β i) (h : ∀ i, i ≠ j → α i = β i) : α = β := by
  have he : ∑ i ∈ univ.erase j, α i = ∑ i ∈ univ.erase j, β i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [← add_sum_erase univ α (mem_univ j), ← add_sum_erase univ β (mem_univ j), he] at deg
  funext i
  by_cases hi : i = j
  · subst i
    exact add_right_cancel deg
  exact h i hi

-- t is the squared radius. The normalized radial measure is dt.
def radial (k : ℕ) (t : ℝ) := (k : ℝ)^2 * t^(k-1)

theorem radial_integral (k : ℕ) : (∫ t in (0:ℝ)..1, radial k t) = k := by
  cases k with
  | zero => simp [radial]
  | succ k =>
    unfold radial
    rw [intervalIntegral.integral_const_mul, Nat.succ_sub_one, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.cast_succ]
    field_simp
    ring

def deleted (w : ℝ) (j : Fin n) (α : Fin n → ℕ) :=
  ∏ i ∈ univ.erase j, b w (α i)

theorem cancel_weight (hw : 0 ≤ w) (hu : w ≤ 1)
    (j : Fin n) (α : Fin n → ℕ) (x : ℝ) :
    (α j : ℝ) * (x / deleted w j α) =
      (α j : ℝ) * b w (α j) * (x / d w α) := by
  have hb : 0 < b w (α j) := lt_of_lt_of_le (by positivity) (lower hw hu _)
  unfold d deleted
  rw [← mul_prod_erase univ (fun i => b w (α i)) (mem_univ j)]
  rw [mul_assoc, ← mul_div_assoc (b w (α j)) x, mul_div_mul_left _ _ hb.ne']

def slice (w : ℝ) (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    (j : Fin n) (t : ℝ) :=
  ∑ α ∈ s, radial (α j) t * (‖a α‖^2 / deleted w j α)

theorem slice_integral (hw : 0 ≤ w) (hu : w ≤ 1) (s : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → ℂ) (j : Fin n) :
    (∫ t in (0:ℝ)..1, slice w s a j t) =
      ∑ α ∈ s, (α j : ℝ) * b w (α j) * (‖a α‖^2 / d w α) := by
  unfold slice
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro α _
    rw [intervalIntegral.integral_mul_const, radial_integral, cancel_weight hw hu]
  · intro α _
    apply Continuous.intervalIntegrable
    unfold radial
    fun_prop

theorem V_identity (hw : 0 ≤ w) (hu : w ≤ 1) (s : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → ℂ) (m : ℝ) :
    ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) =
      (∑ j, ∫ t in (0:ℝ)..1, slice w s a j t) / m := by
  simp_rw [slice_integral hw hu]
  rw [Finset.sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro α _
  unfold V
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

theorem regular_bound {r ρ x y : ℝ} (hr : 0 < r) (hu : r ≤ 2)
    (hp : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r^2 * (x+ρ)^(r/2-1) * y ≤
      2*r * (x+ρ)^(r/2-2) * (ρ+r/2*x) * y := by
  have ht : 0 < x+ρ := by positivity
  rw [show r/2-1 = r/2-2+1 by ring, Real.rpow_add_one ht.ne']
  apply mul_le_mul_of_nonneg_right _ hy
  have he := mul_nonneg (show 0 ≤ r*(2-r)*ρ by
    exact mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hu)) hp.le)
    (Real.rpow_nonneg ht.le (r/2-2))
  linarith

theorem V_energy (hw : 0 ≤ w) (hu : w ≤ 1) (hm : 0 < m)
    (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (E : Fin n → ℝ → ℝ)
    (hi : ∀ j, IntervalIntegrable (E j) volume 0 1)
    (he : ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1, slice w s a j t ≤ R^(2/r-1)/r^2 * E j t)
    (hg : (∑ j, ∫ t in (0:ℝ)..1, E j t) ≤ 2*r*m*R) :
    ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) ≤ 2/r * R^(2/r) := by
  rw [V_identity hw hu, div_le_iff₀ hm]
  calc
    _ ≤ ∑ j, R^(2/r-1)/r^2 * ∫ t in (0:ℝ)..1, E j t := by
      apply sum_le_sum
      intro j _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one _ ((hi j).const_mul _) (he j)
      apply Continuous.intervalIntegrable
      unfold slice radial
      fun_prop
    _ ≤ R^(2/r-1)/r^2 * (2*r*m*R) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one hR.ne']
      field_simp
      ring

#print axioms recover_index
#print axioms radial_integral
#print axioms cancel_weight
#print axioms slice_integral
#print axioms V_identity
#print axioms regular_bound
#print axioms V_energy

-- R is the regularized mass. E records angular averages of the Laplacian.
theorem V_limit (hw : 0 ≤ w) (hu : w ≤ 1) (hm : 0 < m)
    (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    {r L : ℝ} (hr : 0 < r) (R : ℝ → ℝ)
    (hR : ∀ ρ > 0, 0 < R ρ) (hl : Tendsto R (𝓝[>] 0) (𝓝 L))
    (E : ℝ → Fin n → ℝ → ℝ)
    (hi : ∀ ρ > 0, ∀ j, IntervalIntegrable (E ρ j) volume 0 1)
    (he : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      slice w s a j t ≤ (R ρ)^(2/r-1)/r^2 * E ρ j t)
    (hg : ∀ ρ > 0, (∑ j, ∫ t in (0:ℝ)..1, E ρ j t) ≤ 2*r*m*R ρ) :
    ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) ≤ 2/r * L^(2/r) := by
  have hpow : Continuous (fun x : ℝ => x^(2/r)) :=
    Real.continuous_rpow_const (by positivity : 0 ≤ 2/r)
  have ht : Tendsto (fun ρ => 2/r * (R ρ)^(2/r)) (𝓝[>] 0) (𝓝 (2/r * L^(2/r))) :=
    (hpow.continuousAt.tendsto.comp hl).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact V_energy hw hu hm s a hr (hR ρ hρ) (E ρ) (hi ρ hρ) (he ρ hρ) (hg ρ hρ)

#print axioms V_limit
end Helson

namespace Helson
open MeasureTheory Filter
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem geometric_integral {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, (f x)^p * (g x)^(1-p) ∂μ) ≤
      (∫ x, f x ∂μ)^p * (∫ x, g x ∂μ)^(1-p) := by
  have ht : 0 < 1-p := by linarith
  have hc : Real.HolderConjugate p⁻¹ (1-p)⁻¹ := by
    rw [Real.holderConjugate_iff]
    exact ⟨(one_lt_inv₀ hp).mpr hu, by simp⟩
  have hs (a : X → ℝ) : HasCompactSupport a := (isClosed_tsupport a).isCompact
  have F : Continuous (fun x => (f x)^p) := (Real.continuous_rpow_const hp.le).comp hf
  have G : Continuous (fun x => (g x)^(1-p)) := (Real.continuous_rpow_const ht.le).comp hg
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hc
    (f := fun x => (f x)^p) (g := fun x => (g x)^(1-p))
    (Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (hg0 x) _)
    (F.memLp_of_hasCompactSupport (hs _)) (G.memLp_of_hasCompactSupport (hs _))
  simp only [one_div, inv_inv, ← Real.rpow_mul (hf0 _), ← Real.rpow_mul (hg0 _),
    mul_inv_cancel₀ hp.ne', mul_inv_cancel₀ ht.ne', Real.rpow_one] at hi
  exact hi

theorem weighted_holder {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (h D : X → ℝ) (hh : Continuous h) (hd : Continuous D)
    (hh0 : ∀ x, 0 < h x) (hd0 : ∀ x, 0 ≤ D x) :
    (∫ x, (D x)^p ∂μ)^(1/p) ≤
      (∫ x, (h x)^p ∂μ)^(1/p-1) * ∫ x, (h x)^(p-1) * D x ∂μ := by
  let f := fun x => (h x)^(p-1) * D x
  let g := fun x => (h x)^p
  have hf : Continuous f := (hh.rpow_const (fun x => Or.inl (hh0 x).ne')).mul hd
  have hg : Continuous g := (Real.continuous_rpow_const hp.le).comp hh
  have hf0 (x) : 0 ≤ f x := mul_nonneg (Real.rpow_nonneg (hh0 x).le _) (hd0 x)
  have hg0 (x) : 0 ≤ g x := Real.rpow_nonneg (hh0 x).le _
  have he (x) : (f x)^p * (g x)^(1-p) = (D x)^p := by
    unfold f g
    rw [Real.mul_rpow (Real.rpow_nonneg (hh0 x).le _) (hd0 x),
      ← Real.rpow_mul (hh0 x).le, ← Real.rpow_mul (hh0 x).le,
      mul_right_comm, ← Real.rpow_add (hh0 x), show (p-1)*p+p*(1-p) = 0 by ring,
      Real.rpow_zero, one_mul]
  have hi := geometric_integral μ hp hu f g hf hg hf0 hg0
  simp_rw [he] at hi
  have hf1 : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hg1 : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  apply le_trans (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hd0 x) _) hi
    (by positivity : 0 ≤ 1/p))
  rw [Real.mul_rpow (Real.rpow_nonneg hf1 _) (Real.rpow_nonneg hg1 _),
    ← Real.rpow_mul hf1, ← Real.rpow_mul hg1, show p*(1/p) = 1 by field_simp,
    show (1-p)*(1/p) = 1/p-1 by field_simp, Real.rpow_one, mul_comm]

open Topology

theorem mass_limit {p : ℝ} (hp : 0 < p) (u : X → ℝ) (hu : Continuous u) :
    Tendsto (fun ρ : ℝ => ∫ x, (u x + ρ)^p ∂μ) (𝓝[>] 0) (𝓝 (∫ x, (u x)^p ∂μ)) := by
  have hc : Continuous (Function.uncurry (fun (ρ : ℝ) (x : X) => (u x + ρ)^p)) :=
    (Real.continuous_rpow_const hp.le).comp ((hu.comp continuous_snd).add continuous_fst)
  have hi := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  simp only [Measure.restrict_univ] at hi
  simpa using (hi.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem angular_energy {r ρ R : ℝ} (hr : 0 < r) (hu : r < 2) (hp : 0 < ρ)
    (u D : X → ℝ) (cu : Continuous u) (cd : Continuous D)
    (u0 : ∀ x, 0 ≤ u x) (d0 : ∀ x, 0 ≤ D x)
    (ha : (∫ x, (u x + ρ)^(r/2) ∂μ) ≤ R) :
    (∫ x, (D x)^(r/2) ∂μ)^(2/r) ≤ R^(2/r-1)/r^2 *
      ∫ x, 2*r * (u x+ρ)^(r/2-2) * (ρ+r/2*u x) * D x ∂μ := by
  let h := fun x => u x + ρ
  have ch : Continuous h := cu.add continuous_const
  have h0 (x) : 0 < h x := add_pos_of_nonneg_of_pos (u0 x) hp
  have hq := weighted_holder μ (p := r/2) (by positivity) (by linarith) h D ch cd h0 d0
  rw [show 1/(r/2) = 2/r by field_simp] at hq
  have he : 0 ≤ 2/r-1 := sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by linarith))
  have hA : 0 ≤ ∫ x, (h x)^(r/2) ∂μ := integral_nonneg fun x => Real.rpow_nonneg (h0 x).le _
  have hB : 0 ≤ ∫ x, (h x)^(r/2-1) * D x ∂μ :=
    integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (h0 x).le _) (d0 x)
  apply le_trans hq
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul (Real.rpow_le_rpow hA ha he) _ hB (Real.rpow_nonneg (le_trans hA ha) _)
  rw [le_div_iff₀ (by positivity : 0 < r^2), mul_comm, ← integral_const_mul]
  have cp (a : ℝ) : Continuous (fun x => (u x+ρ)^a) :=
    ch.rpow_const (fun x => Or.inl (h0 x).ne')
  have ci (f : X → ℝ) (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact
  unfold h
  apply integral_mono (ci _ (continuous_const.mul ((cp _).mul cd)))
    (ci _ (((continuous_const.mul (cp _)).mul (continuous_const.add (continuous_const.mul cu))).mul cd))
  intro x
  simp only [← mul_assoc]
  exact regular_bound hr hu.le hp (u0 x) (d0 x)

variable {n : ℕ}
-- u and D represent squared moduli on the angular variables, including
-- the phase of the distinguished coordinate. t is the squared radius.
def energy (r ρ : ℝ) (u D : Fin n → ℝ → X → ℝ) (j : Fin n) (t : ℝ) :=
  ∫ x, 2*r * (u j t x+ρ)^(r/2-2) * (ρ+r/2*u j t x) * D j t x ∂μ

theorem V_angular {w m r : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (hm : 0 < m)
    (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    (hr : 0 < r) (hr2 : r < 2) (P : X → ℝ) (cp : Continuous P)
    (u D : Fin n → ℝ → X → ℝ)
    (cu : ∀ j t, Continuous (u j t)) (cd : ∀ j t, Continuous (D j t))
    (u0 : ∀ j t x, 0 ≤ u j t x) (d0 : ∀ j t x, 0 ≤ D j t x)
    (pos : ∀ ρ > 0, 0 < ∫ x, (P x+ρ)^(r/2) ∂μ)
    (hk : ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1, slice w s a j t ≤
      (∫ x, (D j t x)^(r/2) ∂μ)^(2/r))
    (ha : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      (∫ x, (u j t x+ρ)^(r/2) ∂μ) ≤ ∫ x, (P x+ρ)^(r/2) ∂μ)
    (hi : ∀ ρ > 0, ∀ j, IntervalIntegrable (energy μ r ρ u D j) volume 0 1)
    (hg : ∀ ρ > 0, (∑ j, ∫ t in (0:ℝ)..1, energy μ r ρ u D j t) ≤
      2*r*m*(∫ x, (P x+ρ)^(r/2) ∂μ)) :
    ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) ≤ 2/r * (∫ x, (P x)^(r/2) ∂μ)^(2/r) := by
  apply V_limit hw hu hm s a hr _ pos (mass_limit μ (by positivity) P cp)
    (fun ρ => energy μ r ρ u D) hi _ hg
  intro ρ hρ j t ht
  exact le_trans (hk j t ht) (angular_energy μ hr hr2 hρ _ _ (cu j t) (cd j t)
    (u0 j t) (d0 j t) (ha ρ hρ j t ht))

#print axioms geometric_integral
#print axioms weighted_holder
#print axioms mass_limit
#print axioms angular_energy
#print axioms V_angular
end Helson

namespace Helson
open MeasureTheory
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  {n : ℕ} {r ρ : ℝ}

theorem mass_pos (P : X → ℝ) (cp : Continuous P) (p0 : ∀ x, 0 ≤ P x)
    (hr : 0 < r) (hp : 0 < ρ) : 0 < ∫ x, (P x+ρ)^(r/2) ∂μ := by
  have hc : Continuous (fun x => (P x+ρ)^(r/2)) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ r/2)).comp (cp.add continuous_const)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (isClosed_tsupport _).isCompact
  have h : (∫ _ : X, ρ^(r/2) ∂μ) ≤ ∫ x, (P x+ρ)^(r/2) ∂μ :=
    integral_mono (integrable_const _) hi fun x =>
      Real.rpow_le_rpow hp.le (le_add_of_nonneg_left (p0 x)) (by positivity)
  rw [integral_const] at h
  simpa using lt_of_lt_of_le (show 0 < μ.real Set.univ • ρ^(r/2) by
    simp; positivity) h

theorem mean_continuous (u : ℝ → X → ℝ) (cu : Continuous u.uncurry)
    (hr : 0 < r) (ρ : ℝ) : Continuous (fun t => ∫ x, (u t x+ρ)^(r/2) ∂μ) := by
  have hc : Continuous (Function.uncurry (fun t x => (u t x+ρ)^(r/2))) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ r/2)).comp (cu.add continuous_const)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ

theorem energy_continuous (u D : Fin n → ℝ → X → ℝ) (j : Fin n)
    (cu : Continuous (u j).uncurry) (cd : Continuous (D j).uncurry)
    (u0 : ∀ t x, 0 ≤ u j t x) (hp : 0 < ρ) (r : ℝ) :
    Continuous (energy μ r ρ u D j) := by
  have hc : Continuous (Function.uncurry (fun t x =>
      2*r * (u j t x+ρ)^(r/2-2) * (ρ+r/2*u j t x) * D j t x)) :=
    ((continuous_const.mul ((cu.add continuous_const).rpow_const
      (fun z => Or.inl (add_pos_of_nonneg_of_pos (u0 z.1 z.2) hp).ne'))).mul
      (continuous_const.add (continuous_const.mul cu))).mul cd
  simpa only [Measure.restrict_univ, energy] using
    continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsProbabilityMeasure μ] in
theorem energy_nonneg (u D : Fin n → ℝ → X → ℝ) (j : Fin n)
    (u0 : ∀ t x, 0 ≤ u j t x) (d0 : ∀ t x, 0 ≤ D j t x)
    (hr : 0 < r) (hp : 0 < ρ) (t : ℝ) : 0 ≤ energy μ r ρ u D j t := by
  apply integral_nonneg
  intro x
  have := u0 t x
  have hd := d0 t x
  dsimp
  positivity

-- In squared radius t, F = 4t A' and F' is the mean Laplacian.
theorem radial_control (A F E : ℝ → ℝ) (ca : Continuous A)
    (cf : ContinuousOn F (Set.Icc 0 1)) (ce : Continuous E)
    (hz : F 0 = 0) (he : ∀ t, 0 ≤ E t)
    (da : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt A (F t / (4*t)) t)
    (df : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (E t) t) :
    MonotoneOn A (Set.Icc 0 1) ∧ (∫ t in (0:ℝ)..1, E t) = F 1 := by
  have mf : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := E) (convex_Icc _ _) cf
    · rw [interior_Icc]
      exact fun t ht => (df t ht).hasDerivWithinAt
    exact fun t _ => he t
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => F t / (4*t))
      (convex_Icc _ _) ca.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (da t ht).hasDerivWithinAt
    rw [interior_Icc]
    intro t ht
    have hf := mf (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self ht) ht.1.le
    rw [hz] at hf
    exact div_nonneg hf (mul_nonneg (by norm_num) ht.1.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cf df
    (ce.intervalIntegrable _ _), hz, sub_zero]

theorem boundary_bound (P : X → ℝ) (cp : Continuous P) (p0 : ∀ x, 0 ≤ P x)
    (r : ℝ) (hp : 0 < ρ) :
    (∫ x, (P x+ρ)^(r/2-1)*P x ∂μ) ≤ ∫ x, (P x+ρ)^(r/2) ∂μ := by
  have h (x) := add_pos_of_nonneg_of_pos (p0 x) hp
  have hc (a : ℝ) : Continuous (fun x => (P x+ρ)^a) :=
    (cp.add continuous_const).rpow_const (fun x => Or.inl (h x).ne')
  have hi (f : X → ℝ) (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact
  apply integral_mono (hi _ ((hc _).mul cp)) (hi _ (hc _))
  intro x
  dsimp
  rw [Real.rpow_sub_one (h x).ne', div_mul_eq_mul_div, div_le_iff₀ (h x)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le)
    (Real.rpow_nonneg (h x).le _)

def meanPower (r ρ : ℝ) (u : ℝ → X → ℝ) (t : ℝ) :=
  ∫ x, (u t x+ρ)^(r/2) ∂μ

theorem V_radial {w m : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) (hm : 0 < m)
    (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℂ)
    (hr : 0 < r) (hr2 : r < 2) (P : X → ℝ) (cp : Continuous P) (p0 : ∀ x, 0 ≤ P x)
    (u D : Fin n → ℝ → X → ℝ)
    (cu : ∀ j, Continuous (u j).uncurry) (cd : ∀ j, Continuous (D j).uncurry)
    (u0 : ∀ j t x, 0 ≤ u j t x) (d0 : ∀ j t x, 0 ≤ D j t x)
    (edge : ∀ j, u j 1 = P)
    (hk : ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1, slice w s a j t ≤
      (∫ x, (D j t x)^(r/2) ∂μ)^(2/r))
    (F : ℝ → Fin n → ℝ → ℝ)
    (cf : ∀ ρ > 0, ∀ j, ContinuousOn (F ρ j) (Set.Icc 0 1))
    (fz : ∀ ρ > 0, ∀ j, F ρ j 0 = 0)
    (da : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (meanPower μ r ρ (u j)) (F ρ j t / (4*t)) t)
    (df : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (F ρ j) (energy μ r ρ u D j t) t)
    (euler : ∀ ρ > 0, ∑ j, F ρ j 1 = 2*r*m*(∫ x, (P x+ρ)^(r/2-1)*P x ∂μ)) :
    ∑ α ∈ s, V w m α * (‖a α‖^2 / d w α) ≤ 2/r * (∫ x, (P x)^(r/2) ∂μ)^(2/r) := by
  have ec := fun ρ (hp : 0 < ρ) j => energy_continuous μ u D j (cu j) (cd j) (u0 j) hp r
  have aux := fun ρ (hp : 0 < ρ) j =>
    radial_control (meanPower μ r ρ (u j)) (F ρ j) (energy μ r ρ u D j)
      (mean_continuous μ _ (cu j) hr ρ) (cf ρ hp j) (ec ρ hp j) (fz ρ hp j)
      (energy_nonneg μ u D j (u0 j) (d0 j) hr hp) (da ρ hp j) (df ρ hp j)
  apply V_angular μ hw hu hm s a hr hr2 P cp u D
    (fun j t => (cu j).comp (continuous_const.prodMk continuous_id))
    (fun j t => (cd j).comp (continuous_const.prodMk continuous_id))
    u0 d0 (fun _ hp => mass_pos μ P cp p0 hr hp) hk _
    (fun ρ hp j => (ec ρ hp j).intervalIntegrable _ _) _
  · intro ρ hp j t ht
    have h := (aux ρ hp j).1 (Set.Ioo_subset_Icc_self ht)
      (Set.right_mem_Icc.mpr zero_le_one) ht.2.le
    unfold meanPower at h
    rw [edge j] at h
    exact h
  intro ρ hp
  rw [Finset.sum_congr rfl (fun j _ => (aux ρ hp j).2), euler ρ hp]
  exact mul_le_mul_of_nonneg_left (boundary_bound μ P cp p0 r hp) (by positivity)

#print axioms mass_pos
#print axioms mean_continuous
#print axioms energy_continuous
#print axioms energy_nonneg
#print axioms radial_control
#print axioms boundary_bound
#print axioms V_radial
end Helson

namespace Helson
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ}

theorem euler_eval (hp : P.IsHomogeneous m) (z : Fin n → ℂ) :
    ∑ j, z j * eval z (pderiv j P) = (m : ℂ) * eval z P := by
  simpa [map_sum, map_nsmul, nsmul_eq_mul] using
    congrArg (eval z) hp.sum_X_mul_pderiv

def boundaryTerm (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (j : Fin n) (z : Fin n → ℂ) :=
  2*r * (‖eval z P‖^2+ρ)^(r/2-1) *
    (conj (eval z P) * (z j * eval z (pderiv j P))).re

theorem euler_boundary (hp : P.IsHomogeneous m) (r ρ : ℝ) (z : Fin n → ℂ) :
    ∑ j, boundaryTerm P r ρ j z =
      2*r*m*((‖eval z P‖^2+ρ)^(r/2-1)*‖eval z P‖^2) := by
  unfold boundaryTerm
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, euler_eval hp,
    mul_left_comm (conj _) (m : ℂ), Complex.conj_mul', Complex.mul_re]
  simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  ring

theorem euler_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (hp : P.IsHomogeneous m) (r ρ : ℝ) (z : Y → Fin n → ℂ)
    (hi : ∀ j, Integrable (fun y => boundaryTerm P r ρ j (z y)) μ) :
    (∑ j, ∫ y, boundaryTerm P r ρ j (z y) ∂μ) =
      2*r*m*(∫ y, (‖eval (z y) P‖^2+ρ)^(r/2-1)*‖eval (z y) P‖^2 ∂μ) := by
  rw [← integral_finset_sum _ (fun j _ => hi j), ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => euler_boundary hp r ρ (z y))

#print axioms euler_eval
#print axioms euler_boundary
#print axioms euler_integral

theorem euler_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hp : P.IsHomogeneous m) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (z : Y → Fin n → ℂ) (hz : Continuous z) :
    (∑ j, ∫ y, boundaryTerm P r ρ j (z y) ∂μ) =
      2*r*m*(∫ y, (‖eval (z y) P‖^2+ρ)^(r/2-1)*‖eval (z y) P‖^2 ∂μ) := by
  apply euler_integral μ hp
  intro j
  have hc (Q : MvPolynomial (Fin n) ℂ) : Continuous (fun y => eval (z y) Q) :=
    Q.continuous_eval.comp hz
  have ht : Continuous (fun y => boundaryTerm P r ρ j (z y)) := by
    unfold boundaryTerm
    have hw : Continuous (fun y => (‖eval (z y) P‖^2+ρ)^(r/2-1)) :=
      (((hc P).norm.pow 2).add continuous_const).rpow_const
        (fun y => Or.inl (ne_of_gt (by positivity)))
    exact (continuous_const.mul hw).mul (Complex.continuous_re.comp
      ((hc P).star.mul (((continuous_apply j).comp hz).mul (hc _))))
  exact ht.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

#print axioms euler_compact
end Helson

namespace Helson
open MeasureTheory Filter Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ ν : Measure X}

theorem kl_probability [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : μ ≪ ν) (hi : Integrable (llr μ ν) μ) :
    0 ≤ ∫ x, llr μ ν x ∂μ := by
  simpa [measureReal_def] using InformationTheory.integral_llr_add_mul_log_nonneg ha hi

-- Weighted entropy integrand. Zero factors are allowed.
def ent (a v : ℝ) := a * Real.log (a*v)

theorem ent_split (a b v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ent (a*b) (v*w) = b * ent a v + a * ent b w := by
  unfold ent
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [show a*b*(v*w) = a*v*(b*w) by ring,
      Real.log_mul (mul_ne_zero ha hv) (mul_ne_zero hb hw)]
  ring

theorem ent_fiber (η : Measure Y) (a v : ℝ) (b w : Y → ℝ)
    (hv : v ≠ 0) (hw : ∀ y, w y ≠ 0)
    (hb : Integrable b η) (hn : ∫ y, b y ∂η = 1)
    (hi : Integrable (fun y => ent (b y) (w y)) η) :
    (∫ y, ent (a*b y) (v*w y) ∂η) =
      ent a v + a * ∫ y, ent (b y) (w y) ∂η := by
  simp_rw [ent_split a _ v _ hv (hw _)]
  rw [integral_add (hb.mul_const _) (hi.const_mul _), integral_mul_const,
    integral_const_mul, hn, one_mul]

theorem ent_chain [SFinite μ] (η : Measure Y) [SFinite η] (a v : X → ℝ)
    (b : X → Y → ℝ) (w : Y → ℝ)
    (hv : ∀ x, v x ≠ 0) (hw : ∀ y, w y ≠ 0)
    (hb : ∀ x, Integrable (b x) η) (hn : ∀ x, ∫ y, b x y ∂η = 1)
    (hi : ∀ x, Integrable (fun y => ent (b x y) (w y)) η)
    (hj : Integrable (fun z : X × Y => ent (a z.1*b z.1 z.2) (v z.1*w z.2)) (μ.prod η))
    (ha : Integrable (fun x => ent (a x) (v x)) μ) :
    (∫ z, ent (a z.1*b z.1 z.2) (v z.1*w z.2) ∂μ.prod η) =
      (∫ x, ent (a x) (v x) ∂μ) + ∫ x, a x * (∫ y, ent (b x y) (w y) ∂η) ∂μ := by
  have he (x : X) := ent_fiber η (a x) (v x) (b x) w (hv x) hw (hb x) (hn x) (hi x)
  have ht := hj.integral_prod_left
  rw [integral_prod _ hj]
  simp_rw [he] at ht ⊢
  exact integral_add ha (by simpa only [Pi.sub_def, add_sub_cancel_left] using ht.sub ha)

theorem hellinger_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    t * |a-b| ≤ (1+t^2/2)*(a+b) - 2*(Real.sqrt a * Real.sqrt b) := by
  have h (x y : ℝ) : t * (x^2-y^2) ≤ (1+t^2/2)*(x^2+y^2)-2*(x*y) := by
    nlinarith [sq_nonneg (x-y-t*(x+y)/2), sq_nonneg (t*(x-y)/2)]
  rcases le_total b a with hba|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb] using h (Real.sqrt a) (Real.sqrt b)
  rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, add_comm a b, mul_comm (Real.sqrt a)]
  simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb] using h (Real.sqrt b) (Real.sqrt a)

theorem hellinger_L1 (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h1 : ∫ x, f x ∂μ = 1) (h2 : ∫ x, g x ∂μ = 1) :
    (∫ x, |f x - g x| ∂μ) ≤ 2 * Real.sqrt
      (2*(1 - ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ)) := by
  let t := (∫ x, |f x - g x| ∂μ) / 2
  have ha : Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ := by
    apply (hf.add hg).mono'
    · exact (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x),
      sq_nonneg (Real.sqrt (f x)-Real.sqrt (g x)), hf0 x, hg0 x]
  have h := integral_mono ((hf.sub hg).abs.const_mul t)
    (((hf.add hg).const_mul (1+t^2/2)).sub (ha.const_mul 2))
    (fun x => hellinger_point (hf0 x) (hg0 x) t)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hfg : Integrable (fun x => f x + g x) μ := hf.add hg
  rw [integral_const_mul, integral_sub (hfg.const_mul _) (ha.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hf hg, h1, h2] at h
  have hs : t^2 ≤ 2*(1 - ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ) := by
    unfold t at *
    nlinarith
  have ht := le_trans (le_abs_self t) (Real.sqrt_sq_eq_abs t ▸ Real.sqrt_le_sqrt hs :
    |t| ≤ Real.sqrt (2*(1 - ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ)))
  unfold t at ht
  linarith

theorem polar_disk (f : ℂ → ℝ) :
    (∫ z in Metric.ball (0 : ℂ) 1, f z) =
      ∫ p in polarCoord.target, p.1 *
        (Metric.ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  simp only [smul_eq_mul]

theorem factorial_scale :
    Tendsto (fun n : ℕ => Real.sqrt ((n.factorial : ℝ) /
      (Real.sqrt (2*n : ℝ) * (n / Real.exp 1)^n))) atTop (𝓝 (Real.sqrt (Real.sqrt Real.pi))) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi

theorem radial_derivative [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    [IsFiniteMeasure μ] (u du : ℝ → X → ℝ) (p ρ t ε : ℝ) (hp : 0 < ρ) (he : 0 < ε)
    (hu : Continuous u.uncurry) (hu0 : ∀ s x, 0 ≤ u s x)
    (hd : ContinuousOn du.uncurry (Metric.closedBall t ε ×ˢ Set.univ))
    (h : ∀ x, ∀ s ∈ Metric.ball t ε, HasDerivAt (fun y => u y x) (du s x) s) :
    HasDerivAt (fun y => ∫ x, (u y x+ρ)^p ∂μ)
      (∫ x, p * (u t x+ρ)^(p-1) * du t x ∂μ) t := by
  let F := fun y x => (u y x+ρ)^p
  let G := fun y x => p * (u y x+ρ)^(p-1) * du y x
  have hc (a : ℝ) : Continuous (fun z : ℝ × X => (u z.1 z.2+ρ)^a) :=
    (hu.add continuous_const).rpow_const
      (fun z => Or.inl (add_pos_of_nonneg_of_pos (hu0 z.1 z.2) hp).ne')
  have hf (s : ℝ) : Continuous (F s) :=
    (hc p).comp (continuous_const.prodMk continuous_id)
  have hg : ContinuousOn G.uncurry (Metric.closedBall t ε ×ˢ Set.univ) :=
    (continuous_const.mul (hc (p-1))).continuousOn.mul hd
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t ε).prod isCompact_univ).bddAbove_image hg.norm
  have hgt : Continuous (G t) := by
    apply hg.comp_continuous (continuous_const.prodMk continuous_id)
    exact fun x => ⟨Metric.mem_closedBall_self he.le, Set.mem_univ x⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := G) (bound := fun _ => C) he (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    ((hf t).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    hgt.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with x s hs
    exact hC ⟨(s,x), ⟨Metric.ball_subset_closedBall hs, Set.mem_univ x⟩, rfl⟩
  filter_upwards with x s hs
  have hs' := ((h x s hs).add_const ρ).rpow_const
    (p := p) (Or.inl (add_pos_of_nonneg_of_pos (hu0 s x) hp).ne')
  convert hs' using 1
  unfold G
  ring

theorem rotation_bound (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h1 : ∫ x, f x ∂μ = 1) (h2 : ∫ x, g x ∂μ = 1)
    {η d : ℝ} (h : d ≤ 2*η + ∫ x, |f x-g x| ∂μ) :
    d ≤ 2*η + 2 * Real.sqrt (2*(1 - ∫ x, Real.sqrt (f x) * Real.sqrt (g x) ∂μ)) :=
  le_trans h (add_le_add_left (hellinger_L1 f g hf hg hf0 hg0 h1 h2) _)

def deficit (μ : Measure X) (a v : X → ℝ) (c : ℝ) :=
  -(∫ x, ent (a x) (v x) ∂μ) - c

theorem deficit_chain [SFinite μ] (η : Measure Y) [SFinite η] (a v : X → ℝ)
    (b : X → Y → ℝ) (w : Y → ℝ) (c d : ℝ)
    (hv : ∀ x, v x ≠ 0) (hw : ∀ y, w y ≠ 0)
    (hb : ∀ x, Integrable (b x) η) (hn : ∀ x, ∫ y, b x y ∂η = 1)
    (hi : ∀ x, Integrable (fun y => ent (b x y) (w y)) η)
    (hj : Integrable (fun z : X × Y => ent (a z.1*b z.1 z.2) (v z.1*w z.2)) (μ.prod η))
    (ha : Integrable (fun x => ent (a x) (v x)) μ)
    (ia : Integrable a μ) (na : ∫ x, a x ∂μ = 1) :
    deficit (μ.prod η) (fun z => a z.1*b z.1 z.2) (fun z => v z.1*w z.2) (c+d) =
      deficit μ a v c + ∫ x, a x * deficit η (b x) w d ∂μ := by
  have he (x : X) := ent_fiber η (a x) (v x) (b x) w (hv x) hw (hb x) (hn x) (hi x)
  have ht := hj.integral_prod_left
  simp_rw [he] at ht
  have hi' : Integrable (fun x => a x * ∫ y, ent (b x y) (w y) ∂η) μ := by
    simpa only [Pi.sub_def, add_sub_cancel_left] using ht.sub ha
  unfold deficit
  rw [ent_chain η a v b w hv hw hb hn hi hj ha]
  simp_rw [mul_sub, mul_neg]
  have hneg : Integrable (fun x => -(a x * ∫ y, ent (b x y) (w y) ∂η)) μ := hi'.neg
  rw [integral_sub hneg (ia.mul_const d), integral_neg, integral_mul_const, na]
  ring
#print axioms kl_probability
#print axioms ent_split
#print axioms ent_fiber
#print axioms ent_chain
#print axioms hellinger_point
#print axioms hellinger_L1
#print axioms polar_disk
#print axioms factorial_scale
#print axioms radial_derivative
#print axioms rotation_bound
#print axioms deficit_chain
end Helson

namespace Helson
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem dv_point {a b h Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a → 0 < b) (hh : 0 < h) (hz : 0 < Z) :
    a * Real.log h ≤ a * Real.log (a/b) + Real.log Z * a + h*b/Z - a := by
  rcases ha.eq_or_lt with he|hp
  · subst a
    simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    positivity
  have hbp := hab hp
  have aux := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < h*b/Z/a by positivity)) hp.le
  rw [Real.log_div (by positivity) hp.ne', Real.log_div (by positivity) hz.ne',
    Real.log_mul hh.ne' hbp.ne', mul_sub a (h*b/Z/a) 1, mul_div_cancel₀ _ hp.ne'] at aux
  rw [Real.log_div hp.ne' hbp.ne']
  linarith

theorem angular_test (q v h : X → ℝ) (iq : Integrable q μ) (nq : ∫ x, q x ∂μ = 1)
    (q0 : ∀ᵐ x ∂μ, 0 ≤ q x) (v0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (ac : ∀ᵐ x ∂μ, 0 < q x → 0 < v x)
    (ih : Integrable (fun x => h x * v x) μ)
    (hz : 0 < ∫ x, h x * v x ∂μ) (h1 : ∀ᵐ x ∂μ, 1 ≤ h x)
    (mh : AEMeasurable h μ)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) μ) :
    (∫ x, q x * Real.log (h x) ∂μ) ≤
      (∫ x, q x * Real.log (q x / v x) ∂μ) + Real.log (∫ x, h x * v x ∂μ) := by
  let Z := ∫ x, h x * v x ∂μ
  have ib := ((ik.add (iq.const_mul (Real.log Z))).add (ih.div_const Z)).sub iq
  have hle : ∀ᵐ x ∂μ, q x * Real.log (h x) ≤
      q x * Real.log (q x/v x) + Real.log Z * q x + h x*v x/Z - q x := by
    filter_upwards [q0,v0,ac,h1] with x hx hv ha hh
    exact dv_point hx hv ha (by linarith) hz
  have il : Integrable (fun x => q x * Real.log (h x)) μ := by
    apply ib.mono' (iq.aestronglyMeasurable.mul mh.log.aestronglyMeasurable)
    filter_upwards [hle,q0,h1] with x hx hq hh
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (Real.log_nonneg hh))]
    exact hx
  have hi := integral_mono_ae il ib hle
  simp only [Pi.sub_apply, Pi.add_apply] at hi
  have i1 : Integrable (fun x => q x * Real.log (q x/v x) + Real.log Z * q x) μ :=
    ik.add (iq.const_mul _)
  have i2 : Integrable (fun x => q x * Real.log (q x/v x) + Real.log Z * q x + h x*v x/Z) μ :=
    i1.add (ih.div_const _)
  rw [integral_sub i2 iq, integral_add i1 (ih.div_const _), integral_add ik (iq.const_mul _),
    integral_const_mul, integral_div, nq, div_self hz.ne'] at hi
  unfold Z at hi
  linarith

theorem event_test (q v : X → ℝ) (iq : Integrable q μ) (iv : Integrable v μ)
    (nq : ∫ x, q x ∂μ = 1) (nv : ∫ x, v x ∂μ = 1)
    (q0 : ∀ᵐ x ∂μ, 0 ≤ q x) (v0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (ac : ∀ᵐ x ∂μ, 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) μ)
    {B : Set X} (hb : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    t * (∫ x in B, q x ∂μ) ≤ (∫ x, q x * Real.log (q x/v x) ∂μ) +
      Real.log (1 + (Real.exp t - 1) * ∫ x in B, v x ∂μ) := by
  classical
  let h := fun x => if x ∈ B then Real.exp t else 1
  have hm : Measurable h := Measurable.ite hb measurable_const measurable_const
  have h1 (x) : 1 ≤ h x := by
    unfold h
    split
    · exact Real.one_le_exp_iff.mpr ht
    exact le_rfl
  have eq : (fun x => h x * v x) = (fun x => v x + (Real.exp t-1)*B.indicator v x) := by
    funext x
    by_cases hx : x ∈ B <;> simp [h,hx]
    ring
  have il : Integrable (fun x => h x * v x) μ := by
    rw [eq]
    exact iv.add ((iv.indicator hb).const_mul _)
  have iz : (∫ x, h x * v x ∂μ) = 1+(Real.exp t-1)*(∫ x in B, v x ∂μ) := by
    rw [show (∫ x, h x * v x ∂μ) = ∫ x, v x + (Real.exp t-1)*B.indicator v x ∂μ
      from congrArg (fun f => ∫ x, f x ∂μ) eq,
      integral_add iv ((iv.indicator hb).const_mul _), integral_const_mul, integral_indicator hb, nv]
  have hz : 0 < ∫ x, h x * v x ∂μ := by
    rw [iz]
    have hv : 0 ≤ ∫ x in B, v x ∂μ := integral_nonneg_of_ae (ae_restrict_of_ae v0)
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)) hv)
  have hi := angular_test q v h iq nq q0 v0 ac il hz (Filter.Eventually.of_forall h1)
    hm.aemeasurable ik
  have he (x) : q x * Real.log (h x) = t * B.indicator q x := by
    by_cases hx : x ∈ B <;> simp [h,hx,mul_comm]
  simp_rw [he] at hi
  rwa [integral_const_mul, integral_indicator hb, iz] at hi

theorem event_log {t K b : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hb : 0 ≤ b) (he : b ≤ Real.exp (K-t)) :
    Real.log (1+(Real.exp t-1)*b) ≤ K+1 := by
  have hp := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hx : Real.exp t * b ≤ Real.exp K := by
    apply le_trans (mul_le_mul_of_nonneg_left he (Real.exp_pos t).le)
    rw [← Real.exp_add, add_sub_cancel]
  have h1 : 1+(Real.exp t-1)*b ≤ Real.exp K * 2 := by
    nlinarith [Real.one_le_exp_iff.mpr hk]
  apply le_trans (Real.log_le_log (by positivity) h1)
  rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem correlation_decay (q v : X → ℝ) (iq : Integrable q μ) (iv : Integrable v μ)
    (nq : ∫ x, q x ∂μ = 1) (nv : ∫ x, v x ∂μ = 1)
    (q0 : ∀ᵐ x ∂μ, 0 ≤ q x) (v0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (ac : ∀ᵐ x ∂μ, 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) μ)
    {B : Set X} (hb : MeasurableSet B) {c M C L z : ℝ}
    (hc : 0 < c) (hm : 0 < M) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (kl : (∫ x, q x * Real.log (q x/v x) ∂μ) ≤ L)
    (aff : (∫ x in B, v x ∂μ) ≤ Real.exp (C*L-c*M))
    (hz : |z| ≤ 1) (h4 : |z|^4 ≤ 4 * ∫ x in B, q x ∂μ) :
    |z| ≤ min 1 ((4*(L+C*L+1)/c/M)^(1/4 : ℝ)) := by
  have ht := mul_pos hc hm
  have h := event_test q v iq iv nq nv q0 v0 ac ik hb ht.le
  have he := event_log ht.le (mul_nonneg hC hl) (integral_nonneg_of_ae
    (ae_restrict_of_ae v0)) aff
  have ha : c*M * (∫ x in B, q x ∂μ) ≤ L+C*L+1 := by linarith
  have bound : |z|^4 ≤ 4*(L+C*L+1)/c/M := by
    rw [le_div_iff₀ hm, le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left h4 ht.le]
  apply le_min hz
  have hr := Real.rpow_le_rpow (by positivity) bound (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast_mul (abs_nonneg z)] at hr
  norm_num at hr
  exact hr

theorem overlap_fourth (q q' : X → ℝ) (iq : Integrable q μ) (iq' : Integrable q' μ)
    (q0 : ∀ᵐ x ∂μ, 0 ≤ q x) (q0' : ∀ᵐ x ∂μ, 0 ≤ q' x)
    (nq' : ∫ x, q' x ∂μ = 1) (B : Set X) {z : ℝ}
    (hs : |z|^2 ≤ 2 * ∫ x in B, Real.sqrt (q x) * Real.sqrt (q' x) ∂μ) :
    |z|^4 ≤ 4 * ∫ x in B, q x ∂μ := by
  let f := fun x => Real.sqrt (q x) * Real.sqrt (q' x)
  have hi : Integrable f μ := by
    apply (iq.add iq').mono'
    · exact (Real.continuous_sqrt.comp_aestronglyMeasurable iq.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable iq'.aestronglyMeasurable)
    filter_upwards [q0,q0'] with x hx hy
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt (q x)-Real.sqrt (q' x))]
  let t := ∫ x in B, f x ∂μ
  have he : ∀ᵐ x ∂μ.restrict B, 2*t*f x ≤ q x + t^2*q' x := by
    filter_upwards [ae_restrict_of_ae q0,ae_restrict_of_ae q0'] with x hx hy
    unfold f
    nlinarith [sq_nonneg (Real.sqrt (q x) - t*Real.sqrt (q' x)),
      Real.sq_sqrt hx, congrArg (fun a : ℝ => t^2*a) (Real.sq_sqrt hy)]
  have hj := integral_mono_ae (hi.integrableOn.const_mul (2*t))
    (iq.integrableOn.add (iq'.integrableOn.const_mul (t^2))) he
  have hB : (∫ x in B, q' x ∂μ) ≤ 1 := by
    rw [← nq']
    exact setIntegral_le_integral iq' q0'
  simp only [Pi.add_apply] at hj
  rw [integral_const_mul, integral_add iq.integrableOn (iq'.integrableOn.const_mul _),
    integral_const_mul] at hj
  change 2*t*t ≤ _ at hj
  change |z|^2 ≤ 2*t at hs
  have hsq := pow_le_pow_left₀ (sq_nonneg |z|) hs 2
  nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg t)]

theorem event_affinity (v v' : X → ℝ) (iv : Integrable v μ)
    (ia : Integrable (fun x => Real.sqrt (v x) * Real.sqrt (v' x)) μ)
    (v0 : ∀ᵐ x ∂μ, 0 ≤ v x) (B : Set X)
    (hb : ∀ᵐ x ∂μ.restrict B, v x ≤ v' x) :
    (∫ x in B, v x ∂μ) ≤ ∫ x, Real.sqrt (v x) * Real.sqrt (v' x) ∂μ := by
  apply le_trans _ (setIntegral_le_integral (s := B) ia
    (Filter.Eventually.of_forall fun x => by positivity))
  apply integral_mono_ae iv.integrableOn ia.integrableOn
  filter_upwards [ae_restrict_of_ae v0,hb] with x hx hy
  exact le_trans (Real.mul_self_sqrt hx).ge
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (Real.sqrt_nonneg _))

theorem decay_from_affinity (q q' v v' : X → ℝ)
    (iq : Integrable q μ) (iq' : Integrable q' μ) (iv : Integrable v μ)
    (ia : Integrable (fun x => Real.sqrt (v x) * Real.sqrt (v' x)) μ)
    (nq : ∫ x, q x ∂μ = 1) (nq' : ∫ x, q' x ∂μ = 1) (nv : ∫ x, v x ∂μ = 1)
    (q0 : ∀ᵐ x ∂μ, 0 ≤ q x) (q0' : ∀ᵐ x ∂μ, 0 ≤ q' x) (v0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (ac : ∀ᵐ x ∂μ, 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) μ)
    {B : Set X} (hb : MeasurableSet B) (order : ∀ᵐ x ∂μ.restrict B, v x ≤ v' x)
    {c M C L z : ℝ} (hc : 0 < c) (hm : 0 < M) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (kl : (∫ x, q x * Real.log (q x/v x) ∂μ) ≤ L)
    (aff : (∫ x, Real.sqrt (v x) * Real.sqrt (v' x) ∂μ) ≤ Real.exp (C*L-c*M))
    (hz : |z| ≤ 1)
    (hs : |z|^2 ≤ 2 * ∫ x in B, Real.sqrt (q x) * Real.sqrt (q' x) ∂μ) :
    |z| ≤ min 1 ((4*(L+C*L+1)/c/M)^(1/4 : ℝ)) :=
  correlation_decay q v iq iv nq nv q0 v0 ac ik hb hc hm hC hl kl
    (le_trans (event_affinity v v' iv ia v0 B order) aff) hz
    (overlap_fourth q q' iq iq' q0 q0' nq' B hs)
#print axioms dv_point
#print axioms angular_test
#print axioms event_test
#print axioms event_log
#print axioms correlation_decay
#print axioms overlap_fourth
#print axioms event_affinity
#print axioms decay_from_affinity
end Helson

namespace Helson
open MeasureTheory
variable {n : ℕ} {R D : ℝ}

def scale (v K : Fin n → ℝ) (s : ℝ) :=
  ∑ j, v j * min 1 (s*K j)

def cutoff (R : ℝ) := R*(1+Real.log R)^4

theorem scale_mono (v K : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (hk : ∀ j, 0 ≤ K j) :
    Monotone (scale v K) := by
  intro s t h
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (min_le_min_left _ (mul_le_mul_of_nonneg_right h (hk j))) (hv j)

theorem scale_lower (v K : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hr : 0 < R) (eq : scale v K (1/R) = (Real.log R)^4)
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/R) :
    R*(Real.log R)^4*s ≤ scale v K s := by
  rw [← eq, mul_right_comm, scale, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hv j)
  apply le_min
  · exact le_trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      (by rw [mul_comm]; exact (le_div_iff₀ hr).mp hu)
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (1/R*K j)) (by positivity))
  apply le_of_eq
  field_simp
  ring

theorem root_four {x : ℝ} (hx : 0 ≤ x) : (x^4)^(1/4 : ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx]
  norm_num

theorem early_integral (hr : 1 < R) (hd : 0 ≤ D) :
    (∫ s in (1/cutoff R)..(1/R),
      (D/(R*(Real.log R)^4))^(1/4 : ℝ) * s^(-(1/4 : ℝ)-1)) =
      4*D^(1/4 : ℝ) := by
  have hl := Real.log_pos hr
  have hp : 0 < R := by linarith
  have ha : 0 < cutoff R := by unfold cutoff; positivity
  have h0 : (0:ℝ) ∉ Set.uIcc (1/cutoff R) (1/R) := by
    exact fun h => (not_le.mpr (lt_min (by positivity) (by positivity))) h.1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num,h0⟩),
    sub_add_cancel, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    one_div R, one_div (cutoff R), Real.inv_rpow hp.le, Real.inv_rpow ha.le, inv_inv, inv_inv,
    Real.div_rpow hd (by positivity), Real.mul_rpow hp.le (by positivity), root_four hl.le]
  unfold cutoff
  rw [Real.mul_rpow hp.le (by positivity), root_four (by positivity)]
  field_simp
  ring

theorem late_integral (hr : 1 < R) (hd : 0 ≤ D) :
    (∫ s in (1/R)..1, (D/(Real.log R)^4)^(1/4 : ℝ) * (1/s)) = D^(1/4 : ℝ) := by
  have hl := Real.log_pos hr
  have hp : 0 < R := by linarith
  have h0 : (0:ℝ) ∉ Set.uIcc (1/R) 1 :=
    fun h => (not_le.mpr (lt_min (by positivity) (by positivity))) h.1
  rw [intervalIntegral.integral_const_mul, integral_one_div h0,
    one_div (1/R), one_div R, inv_inv, Real.div_rpow hd (by positivity), root_four hl.le,
    div_mul_cancel₀ _ hl.ne']

open intervalIntegral
theorem integrated_decay (v K : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
    (hk : ∀ j, 0 ≤ K j) (hr : 1 ≤ R) (hd : 0 ≤ D)
    (eq : scale v K (1/R) = (Real.log R)^4)
    (B : ℝ → ℝ) (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (decay : ∀ s ∈ Set.Icc (1/cutoff R) 1, |B s| ≤ (D/scale v K s)^(1/4 : ℝ)) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*D^(1/4 : ℝ) := by
  rcases hr.eq_or_lt with he|hr
  · subst R
    simp only [cutoff, Real.log_one, add_zero, one_pow, mul_one, div_one,
      intervalIntegral.integral_same]
    positivity
  have hl := Real.log_pos hr
  have hp : 0 < R := by linarith
  have ha : 0 < cutoff R := by unfold cutoff; positivity
  have hab : 1/cutoff R ≤ 1/R := by
    apply one_div_le_one_div_of_le hp
    exact le_mul_of_one_le_right hp.le (one_le_pow₀ (by linarith))
  have hbc : 1/R ≤ 1 := div_le_self zero_le_one hr.le
  have ab : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) (1/R) :=
    hi.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hab.trans hbc)]
                    exact Set.Icc_subset_Icc le_rfl hbc)
  have bc : IntervalIntegrable (fun s => |B s|/s) volume (1/R) 1 :=
    hi.mono_set (by rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hab.trans hbc)]
                    exact Set.Icc_subset_Icc hab le_rfl)
  rw [← integral_add_adjacent_intervals ab bc, show (5:ℝ)*D^(1/4 : ℝ) =
    4*D^(1/4 : ℝ)+D^(1/4 : ℝ) by ring]
  apply add_le_add
  · rw [← early_integral hr hd]
    have h0 : (0:ℝ) ∉ Set.uIcc (1/cutoff R) (1/R) :=
      fun h => (not_le.mpr (lt_min (by positivity) (by positivity))) h.1
    apply integral_mono_on hab ab ((intervalIntegrable_rpow (Or.inr h0)).const_mul _)
    intro s hs
    have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs.1
    have lower := scale_lower v K hv hp eq hsp.le hs.2
    have hu := (decay s ⟨hs.1, hs.2.trans hbc⟩).trans
      (Real.rpow_le_rpow (div_nonneg hd (le_trans (by positivity) lower))
        (div_le_div_of_nonneg_left hd (by positivity) lower) (by norm_num))
    rw [← div_div] at hu
    rw [Real.rpow_sub_one hsp.ne', Real.rpow_neg hsp.le, ← mul_div_assoc, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hsp.le
    rwa [Real.div_rpow (by positivity : 0 ≤ D/(R*(Real.log R)^4)) hsp.le] at hu
  rw [← late_integral hr hd]
  have hc : ContinuousOn (fun s : ℝ => 1/s) (Set.uIcc (1/R) 1) := by
    rw [Set.uIcc_of_le hbc]
    exact continuousOn_const.div continuousOn_id fun s hs =>
      (show 0 < s from lt_of_lt_of_le (by positivity) hs.1).ne'
  apply integral_mono_on hbc bc (hc.intervalIntegrable.const_mul _)
  intro s hs
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have lower := scale_mono v K hv hk hs.1
  rw [eq] at lower
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right ((decay s ⟨hab.trans hs.1, hs.2⟩).trans
    (Real.rpow_le_rpow (div_nonneg hd (le_trans (by positivity) lower))
      (div_le_div_of_nonneg_left hd (by positivity) lower) (by norm_num))) hsp.le

theorem scale_unique (v K : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (hk : ∀ j, 0 ≤ K j) :
    ∃! R : ℝ, 1 ≤ R ∧ scale v K (1/R) = (Real.log R)^4 := by
  let T := 1 + ∑ j, v j
  have ht : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hv j)
  let f := fun t : ℝ => t^4 - scale v K (1/Real.exp t)
  have hc : Continuous f := by
    unfold f scale
    fun_prop (disch := intro x; exact (Real.exp_pos x).ne')
  have h0 : f 0 ≤ 0 := by
    simp only [f, zero_pow (by decide : 4 ≠ 0), zero_sub, neg_nonpos, scale]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j)
      (le_min zero_le_one (mul_nonneg (by positivity) (hk j)))
  have hT : 0 ≤ f T := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ j, v j := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_right (hv j) (min_le_left _ _)
      _ ≤ T := le_add_of_nonneg_left zero_le_one
      _ ≤ T^4 := le_self_pow₀ ht (by decide)
  obtain ⟨t,hm,he⟩ := intermediate_value_Icc (show 0 ≤ T by linarith)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f T) from ⟨h0,hT⟩)
  have hR := Real.one_le_exp_iff.mpr hm.1
  have hE : scale v K (1/Real.exp t) = (Real.log (Real.exp t))^4 := by
    rw [Real.log_exp]
    exact (sub_eq_zero.mp he).symm
  refine ⟨Real.exp t, ⟨hR,hE⟩, ?_⟩
  rintro y ⟨hy,hy'⟩
  have cmp (a b : ℝ) (ha : 1 ≤ a) (hab : a < b)
      (ea : scale v K (1/a) = (Real.log a)^4)
      (eb : scale v K (1/b) = (Real.log b)^4) : False := by
    have ha0 : 0 < a := by linarith
    have hle := scale_mono v K hv hk (one_div_le_one_div_of_le ha0 hab.le)
    rw [ea,eb] at hle
    exact (not_lt.mpr hle) (pow_lt_pow_left₀ (Real.log_lt_log ha0 hab)
      (Real.log_nonneg ha) (by decide))
  exact le_antisymm (le_of_not_gt fun h => cmp _ _ hR h hE hy')
    (le_of_not_gt fun h => cmp _ _ hy h hy' hE)
#print axioms scale_mono
#print axioms scale_lower
#print axioms root_four
#print axioms early_integral
#print axioms late_integral
#print axioms integrated_decay
#print axioms scale_unique
end Helson

namespace Helson
open Finset
variable {n : ℕ} {R : ℝ}

theorem scale_rank (v K : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (hk : ∀ j, 0 ≤ K j)
    (hr : Real.exp 1 ≤ R) (eq : scale v K (1/R) = (Real.log R)^4)
    {s : ℝ} (hs : 0 ≤ s) :
    1/16 * cutoff R * min s (1/R) ≤ scale v K s := by
  have hp := lt_of_lt_of_le (Real.exp_pos _) hr
  have hl : 1 ≤ Real.log R := by simpa using Real.log_le_log (Real.exp_pos _) hr
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log R)
    (show 1+Real.log R ≤ 2*Real.log R by linarith) 4
  have hA : 1/16 * cutoff R ≤ R*(Real.log R)^4 := by
    unfold cutoff
    linarith [mul_le_mul_of_nonneg_left h4 hp.le]
  have ht := le_min hs (one_div_pos.mpr hp).le
  exact (mul_le_mul_of_nonneg_right hA ht).trans
    ((scale_lower v K hv hp eq ht (min_le_right _ _)).trans
      (scale_mono v K hv hk (min_le_left _ _)))

theorem scale_low_sum (K : Fin n → ℝ) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale (fun j => 1 - (K j)⁻¹) K (1/R) = (Real.log R)^4) :
    ∑ j ∈ univ.filter (fun j => K j ≤ R), (K j - 1) ≤ cutoff R := by
  have hp : 0 < R := by linarith
  let f := fun j => (1 - (K j)⁻¹) * min 1 (1/R * K j)
  have hf (j) : 0 ≤ f j := by
    have h := hk j
    exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))
      (le_min zero_le_one (by positivity))
  calc
    _ = R * ∑ j ∈ univ.filter (fun j => K j ≤ R), f j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have ht := (mem_filter.mp hj).2
      have hkp : 0 < K j := by linarith [hk j]
      unfold f
      rw [one_div_mul_eq_div, min_eq_right ((div_le_one hp).mpr ht)]
      field_simp
    _ ≤ R * scale (fun j => 1 - (K j)⁻¹) K (1/R) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hf j)
    _ ≤ cutoff R := by
      rw [eq]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hr) (by linarith : Real.log R ≤ 1+Real.log R) 4) hp.le

theorem log_share {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x)^4 / (1+Real.log x)^4 ≤ 1 - x⁻¹ := by
  have hp : 0 < x := by linarith
  have hl := Real.log_nonneg hx
  have ht : Real.log x / (1+Real.log x) ≤ 1 - x⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < 1+Real.log x)]
    have he := Real.log_le_sub_one_of_pos hp
    field_simp
    rw [le_div_iff₀ hp]
    nlinarith
  rw [← div_pow]
  exact le_trans (pow_le_of_le_one (by positivity) (ht.trans (by simp [hp.le])) (by decide)) ht

theorem scale_high_sum (K : Fin n → ℝ) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale (fun j => 1 - (K j)⁻¹) K (1/R) = (Real.log R)^4) :
    ∑ j ∈ univ.filter (fun j => R < K j), 1/(1+Real.log (K j))^4 < 1 := by
  let J := univ.filter (fun j => R < K j)
  rcases J.eq_empty_or_nonempty with hj|hj
  · change ∑ j ∈ J, 1/(1+Real.log (K j))^4 < 1
    simp [hj]
  have hp : 0 < R := by linarith
  let f := fun j => (1 - (K j)⁻¹) * min 1 (1/R * K j)
  have hf (j) : 0 ≤ f j := by
    have h := hk j
    exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))
      (le_min zero_le_one (by positivity))
  have hl := Real.log_nonneg hr
  have hsum : (Real.log R)^4 * (∑ j ∈ J, 1/(1+Real.log (K j))^4) < (Real.log R)^4 := by
    rw [mul_sum]
    refine lt_of_lt_of_le (b := ∑ j ∈ J, f j) ?_ ?_
    · apply sum_lt_sum_of_nonempty hj
      intro j h
      have ht : R < K j := (mem_filter.mp h).2
      have hlog := Real.log_le_log hp ht.le
      unfold f
      rw [one_div_mul_eq_div, min_eq_left ((one_le_div hp).mpr ht.le), mul_one, mul_one_div]
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log R)
        (add_le_add_left hlog 1) 4
      exact lt_of_le_of_lt ((div_le_div_of_nonneg_left (by positivity)
        (by positivity : 0 < (1+Real.log R)^4) hpow).trans (log_share hr))
        (sub_lt_sub_left (by simpa only [one_div] using one_div_lt_one_div_of_lt hp ht : (K j)⁻¹ < R⁻¹) _)
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => hf j)
  by_contra! hn
  exact (not_lt_of_ge (le_mul_of_one_le_right (by positivity) hn)) hsum

def diskScale (w : Fin n → ℂ) (j : Fin n) := (1-‖w j‖^2)⁻¹

theorem disk_scale_lemma (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1) :
    ∃! R : ℝ, 1 ≤ R ∧
      scale (fun j => ‖w j‖^2) (diskScale w) (1/R) = (Real.log R)^4 ∧
      (Real.exp 1 ≤ R → ∀ s : ℝ, 0 ≤ s →
        1/16 * cutoff R * min s (1/R) ≤ scale (fun j => ‖w j‖^2) (diskScale w) s) ∧
      (∑ j ∈ univ.filter (fun j => diskScale w j ≤ R), (diskScale w j - 1)) ≤ cutoff R ∧
      (∑ j ∈ univ.filter (fun j => R < diskScale w j), 1/(1+Real.log (diskScale w j))^4) < 1 := by
  have hk (j) : 1 ≤ diskScale w j := by
    unfold diskScale
    have ht : 0 < 1 - ‖w j‖^2 := by nlinarith [hw j, norm_nonneg (w j)]
    exact (one_le_inv₀ ht).mpr (sub_le_self _ (sq_nonneg _))
  have hk0 (j) : 0 ≤ diskScale w j := zero_le_one.trans (hk j)
  obtain ⟨R,⟨hr,he⟩,uniq⟩ := scale_unique (fun j => ‖w j‖^2) (diskScale w)
    (fun _ => sq_nonneg _) hk0
  have h : scale (fun j => 1-(diskScale w j)⁻¹) (diskScale w) (1/R) = (Real.log R)^4 := by
    simpa only [diskScale, inv_inv, sub_sub_cancel] using he
  refine ⟨R, ⟨hr,he,?_,scale_low_sum _ hk hr h,scale_high_sum _ hk hr h⟩, ?_⟩
  · intro hr' s hs
    exact scale_rank _ _ (fun _ => sq_nonneg _) hk0 hr' he hs
  exact fun y hy => uniq y ⟨hy.1,hy.2.1⟩

#print axioms scale_rank
#print axioms scale_low_sum
#print axioms log_share
#print axioms scale_high_sum
#print axioms disk_scale_lemma
end Helson

namespace Helson
open MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {T : X ≃ᵐ X} {n : ℕ}

def overlap (q : X → ℝ) (T : X ≃ᵐ X) (x : X) :=
  Real.sqrt (q x) * Real.sqrt (q (T x))

theorem overlap_integrable (hT : MeasurePreserving T μ μ)
    (q : X → ℝ) (iq : Integrable q μ) (hq : ∀ x, 0 ≤ q x) :
    Integrable (overlap q T) μ := by
  have it := (hT.integrable_comp iq.aestronglyMeasurable).mpr iq
  apply (iq.add it).mono'
  · exact (Real.continuous_sqrt.comp_aestronglyMeasurable iq.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable it.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.add_apply, Function.comp_apply, overlap, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt (hq x), Real.sq_sqrt (hq (T x)), hq x, hq (T x),
    sq_nonneg (Real.sqrt (q x)-Real.sqrt (q (T x)))]

theorem swap_overlap (hT : MeasurePreserving T μ μ) (inv : Function.Involutive T)
    (q v : X → ℝ) (iq : Integrable q μ) (hq : ∀ x, 0 ≤ q x) (mv : Measurable v) :
    (∫ x, overlap q T x ∂μ) ≤
      2 * ∫ x in {x | v x ≤ v (T x)}, overlap q T x ∂μ := by
  classical
  let B := {x | v x ≤ v (T x)}
  have hb : MeasurableSet B := measurableSet_le mv (mv.comp T.measurable)
  let f := B.indicator (overlap q T)
  have hi := overlap_integrable hT q iq hq
  have hf : Integrable f μ := hi.indicator hb
  have ht := (hT.integrable_comp hf.aestronglyMeasurable).mpr hf
  have h : overlap q T ≤ f + f ∘ T := by
    intro x
    have hn (y) : 0 ≤ f y := Set.indicator_nonneg
      (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _
    change overlap q T x ≤ f x + f (T x)
    by_cases hx : x ∈ B
    · exact le_add_of_le_of_nonneg (le_of_eq (Set.indicator_of_mem hx _).symm) (hn _)
    have hy : T x ∈ B := by
      change v (T x) ≤ v (T (T x))
      rw [inv x]
      exact le_of_not_ge hx
    apply le_add_of_nonneg_of_le (hn _)
    unfold f
    rw [Set.indicator_of_mem hy]
    simp only [overlap, inv x, mul_comm, le_refl]
  have ht' : (∫ x, (f ∘ T) x ∂μ) = ∫ x, f x ∂μ := hT.integral_comp' f
  have hle := integral_mono hi (hf.add ht) h
  simp only [Pi.add_apply] at hle
  rw [integral_add hf ht, ht', ← two_mul] at hle
  unfold f at hle
  rwa [integral_indicator hb] at hle

theorem product_affinity (g a K e : Fin n → ℝ) {s c L C : ℝ}
    (hg : ∀ j, 0 ≤ g j)
    (localBound : ∀ j, c*a j*min 1 (s*K j) - e j ≤ 1-g j)
    (budget : ∑ j, e j ≤ C*L) :
    ∏ j, g j ≤ Real.exp (C*L-c*∑ j, a j*min 1 (s*K j)) := by
  calc
    _ ≤ ∏ j, Real.exp (e j-c*(a j*min 1 (s*K j))) := by
      apply Finset.prod_le_prod (fun i _ => hg i)
      intro i _
      linarith [localBound i, Real.add_one_le_exp (e i-c*(a i*min 1 (s*K i)))]
    _ ≤ _ := by
      rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum]
      exact Real.exp_le_exp.mpr (sub_le_sub budget le_rfl)

theorem coupled_decay (hT : MeasurePreserving T μ μ) (inv : Function.Involutive T)
    (q v : X → ℝ) (iq : Integrable q μ) (iv : Integrable v μ) (mv : Measurable v)
    (nq : ∫ x, q x ∂μ = 1) (nv : ∫ x, v x ∂μ = 1)
    (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x)
    (ac : ∀ᵐ x ∂μ, 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) μ)
    (g a K e : Fin n → ℝ) {s c C L z : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L) (hm : 0 < scale a K s)
    (kl : (∫ x, q x * Real.log (q x/v x) ∂μ) ≤ L)
    (factor : (∫ x, overlap v T x ∂μ) = ∏ j, g j)
    (hg : ∀ j, 0 ≤ g j)
    (localBound : ∀ j, c*a j*min 1 (s*K j) - e j ≤ 1-g j)
    (budget : ∑ j, e j ≤ C*L)
    (hz : |z|^2 ≤ ∫ x, overlap q T x ∂μ) :
    |z| ≤ (4*(L+C*L+1)/c/scale a K s)^(1/4 : ℝ) := by
  have it := (hT.integrable_comp iq.aestronglyMeasurable).mpr iq
  have nt : (∫ x, (q ∘ T) x ∂μ) = 1 := (hT.integral_comp' q).trans nq
  have h1 : |z| ≤ 1 := by
    have hj : (∫ x, overlap q T x ∂μ) ≤ 1 := by
      have hle : overlap q T ≤ (fun x => (q x + (q ∘ T) x)/2) := by
        intro x
        dsimp [overlap]
        nlinarith [Real.sq_sqrt (hq x), Real.sq_sqrt (hq (T x)),
          sq_nonneg (Real.sqrt (q x)-Real.sqrt (q (T x)))]
      have hh := integral_mono (overlap_integrable hT q iq hq) ((iq.add it).div_const 2) hle
      simp only [Pi.add_apply] at hh
      rw [integral_div, integral_add iq it, nq, nt] at hh
      linarith
    nlinarith
  have hb : MeasurableSet {x | v x ≤ v (T x)} := measurableSet_le mv (mv.comp T.measurable)
  have ha := le_trans (le_of_eq factor) (product_affinity g a K e hg localBound budget)
  exact le_trans (decay_from_affinity q (q ∘ T) v (v ∘ T) iq it iv
    (overlap_integrable hT v iv hv) nq nt nv (Filter.Eventually.of_forall hq)
    (Filter.Eventually.of_forall fun x => hq (T x)) (Filter.Eventually.of_forall hv)
    ac ik hb (ae_restrict_mem hb) hc hm hC hl kl ha h1
    (hz.trans (swap_overlap hT inv q v iq hq mv))) (min_le_right _ _)

theorem coupled_integral (ρ : ℝ → Measure X) (swap : X ≃ᵐ X)
    (inv : Function.Involutive swap) (q v : X → ℝ)
    (mv : Measurable v) (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x)
    (a K e : Fin n → ℝ) (g : ℝ → Fin n → ℝ) (B : ℝ → ℝ)
    {c C L R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 0 ≤ K j)
    (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4)
    (budget : ∑ j, e j ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (pres : ∀ s ∈ Set.Ioc (0:ℝ) 1, MeasurePreserving swap (ρ s) (ρ s))
    (nq : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∫ x, q x ∂ρ s = 1)
    (nv : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∫ x, v x ∂ρ s = 1)
    (ac : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ᵐ x ∂ρ s, 0 < q x → 0 < v x)
    (ik : ∀ s ∈ Set.Ioc (0:ℝ) 1, Integrable (fun x => q x * Real.log (q x / v x)) (ρ s))
    (kl : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ x, q x * Real.log (q x/v x) ∂ρ s) ≤ L)
    (factor : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ x, overlap v swap x ∂ρ s) = ∏ j, g s j)
    (hg : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, 0 ≤ g s j)
    (localBound : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, c*a j*min 1 (s*K j) - e j ≤ 1-g s j)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1, |B s|^2 ≤ ∫ x, overlap q swap x ∂ρ s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/c)^(1/4 : ℝ) := by
  rcases hr.eq_or_lt with he|hr
  · subst R
    simp only [cutoff, Real.log_one, add_zero, one_pow, mul_one, div_one,
      intervalIntegral.integral_same]
    positivity
  apply integrated_decay a K ha hk hr.le (by positivity) eq B hi
  intro s hs
  have hp : 0 < R := by linarith
  have ht := Real.log_pos hr
  have hcut : 0 < cutoff R := by unfold cutoff; positivity
  have hs' : s ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_of_lt_of_le (by positivity) hs.1, hs.2⟩
  have hm : 0 < scale a K s := by
    rcases le_total s (1/R) with h|h
    · have hsp := hs'.1
      exact lt_of_lt_of_le (by positivity) (scale_lower a K ha hp eq hsp.le h)
    have hb := scale_mono a K ha hk h
    rw [eq] at hb
    exact lt_of_lt_of_le (by positivity) hb
  have iq : Integrable q (ρ s) := by
    by_contra h
    have := nq s hs'
    rw [integral_undef h] at this
    norm_num at this
  have iv : Integrable v (ρ s) := by
    by_contra h
    have := nv s hs'
    rw [integral_undef h] at this
    norm_num at this
  exact coupled_decay (pres s hs') inv q v iq iv mv (nq s hs') (nv s hs') hq hv
    (ac s hs') (ik s hs') (g s) a K e hc hC hl hm (kl s hs') (factor s hs')
    (hg s hs') (localBound s hs') budget (hz s hs')

#print axioms overlap_integrable
#print axioms swap_overlap
#print axioms product_affinity
#print axioms coupled_decay
#print axioms coupled_integral


-- Angular density relative to dt, including 1/(2Real.pi).
def poissonDensity (s t : ℝ) :=
  (1-Real.exp (-s)^2) /
    (2*Real.pi*((1-Real.exp (-s))^2 + 2*Real.exp (-s)*(1-Real.cos t)))

theorem poisson_lower {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) (t : ℝ) :
    s/(4*Real.pi*(s^2+t^2)) ≤ poissonDensity s t := by
  let r := Real.exp (-s)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : 1-r ≤ s := by unfold r; linarith [Real.add_one_le_exp (-s)]
  have h2 : r*(1+s) ≤ 1 := by
    have he : r*Real.exp s = 1 := by unfold r; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp s) hr.le]
  have h3 : s/2 ≤ 1-r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr1.le)]
  have ht : 0 ≤ 1-Real.cos t := sub_nonneg.mpr (Real.cos_le_one t)
  have hd : 0 < (1-r)^2 + 2*r*(1-Real.cos t) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr1)) (by positivity)
  have hd' : (1-r)^2 + 2*r*(1-Real.cos t) ≤ s^2+t^2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := t), mul_nonneg (sub_nonneg.mpr hr1.le) ht,
      pow_le_pow_left₀ (sub_nonneg.mpr hr1.le) h1 2]
  change _ ≤ (1-r^2)/(2*Real.pi*((1-r)^2 + 2*r*(1-Real.cos t)))
  rw [show s/(4*Real.pi*(s^2+t^2)) = (s/2)/(2*Real.pi*(s^2+t^2)) by rw [div_div]; ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2*Real.pi))).trans (div_le_div_of_nonneg_right h3 (by positivity))

theorem poisson_window {s K : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 1 ≤ K)
    (hi : IntegrableOn (poissonDensity s) (Set.Icc (-Real.pi) Real.pi)) :
    (1/(20*Real.pi))*min 1 (s*K) ≤
      ∫ t in Set.Icc (max s (1/K)) (2*max s (1/K)), poissonDensity s t := by
  let u := max s (1/K)
  have kp : 0 < K := by linarith
  have hsu : s ≤ u := le_max_left _ _
  have up := hs.trans_le hsu
  have hu1 : u ≤ 1 := max_le hu (one_div_le_one_div_of_le zero_lt_one hk |>.trans (by norm_num))
  have hw : Set.Icc u (2*u) ⊆ Set.Icc (-Real.pi) Real.pi := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2,Real.pi_gt_three]
  have he : s/u = min 1 (s*K) := by
    unfold u
    rcases le_total s (1/K) with h|h
    · rw [max_eq_right h, min_eq_right ((le_div_iff₀ kp).mp h)]
      field_simp
    rw [max_eq_left h, div_self hs.ne', min_eq_left ((div_le_iff₀ kp).mp h)]
  have hle : (∫ _t in Set.Icc u (2*u), s/(4*Real.pi*(5*u^2))) ≤
      ∫ t in Set.Icc u (2*u), poissonDensity s t := by
    apply setIntegral_mono_on (integrableOn_const.mpr (Or.inr (by simp))) (hi.mono_set hw) measurableSet_Icc
    intro t ht
    apply le_trans _ (poisson_lower hs hu t)
    apply div_le_div_of_nonneg_left hs.le (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [pow_le_pow_left₀ hs.le hsu 2, pow_le_pow_left₀ (up.le.trans ht.1) ht.2 2]
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ 2*u-u),
    smul_eq_mul] at hle
  rw [← he]
  apply le_trans _ hle
  apply le_of_eq
  field_simp
  ring

theorem poisson_average_gap {s K A E : ℝ} (hs : 0 < s) (hu : s ≤ 1) (hk : 1 ≤ K)
    (ha : 0 ≤ A) (φ : ℝ → ℝ)
    (hi : IntegrableOn (poissonDensity s) (Set.Icc (-Real.pi) Real.pi))
    (hn : (∫ t in Set.Icc (-Real.pi) Real.pi, poissonDensity s t) = 1)
    (hf : IntegrableOn (fun t => φ t * poissonDensity s t) (Set.Icc (-Real.pi) Real.pi))
    (gap : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, A*min 1 (K^2*t^2)-E ≤ 1-φ t) :
    A*(1/(20*Real.pi))*min 1 (s*K) - E ≤
      1 - ∫ t in Set.Icc (-Real.pi) Real.pi, φ t * poissonDensity s t := by
  let u := max s (1/K)
  let I := Set.Icc (-Real.pi) Real.pi
  let W := Set.Icc u (2*u)
  have kp : 0 < K := by linarith
  have up : 0 < u := hs.trans_le (le_max_left _ _)
  have hu1 : u ≤ 1 := max_le hu (one_div_le_one_div_of_le zero_lt_one hk |>.trans (by norm_num))
  have hw : W ⊆ I := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2,Real.pi_gt_three]
  have hpos (t) : 0 ≤ poissonDensity s t := le_trans (by positivity) (poisson_lower hs hu t)
  let f := fun t => (1+E)*poissonDensity s t - φ t*poissonDensity s t
  have fi : IntegrableOn f I := (hi.const_mul _).sub hf
  have fn : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have h := gap t ht
    have h0 : 0 ≤ A*min 1 (K^2*t^2) := by positivity
    change 0 ≤ (1+E)*poissonDensity s t - φ t*poissonDensity s t
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (by linarith) (hpos t))
  have hle : (∫ t in W, A * poissonDensity s t) ≤ ∫ t in I, f t := by
    apply le_trans _ (setIntegral_mono_set fi fn (Filter.Eventually.of_forall fun _ hx => hw hx))
    apply setIntegral_mono_on ((hi.mono_set hw).const_mul _) (fi.mono_set hw) measurableSet_Icc
    intro t ht
    have h := gap t (hw ht)
    have hkt : 1 ≤ t*K := (div_le_iff₀ kp).mp ((le_max_right s (1/K)).trans ht.1)
    rw [min_eq_left (by nlinarith [one_le_pow₀ hkt (n := 2)] : 1 ≤ K^2*t^2), mul_one] at h
    unfold f
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (hpos t)
  unfold f I W at hle
  rw [integral_const_mul, integral_sub (hi.const_mul _) hf, integral_const_mul, hn] at hle
  have hb := mul_le_mul_of_nonneg_left (poisson_window hs hu hk hi) ha
  unfold u at hle
  linarith

#print axioms poisson_lower
#print axioms poisson_window
#print axioms poisson_average_gap

theorem poisson_correlation_integral (ρ : ℝ → Measure X) (swap : X ≃ᵐ X)
    (inv : Function.Involutive swap) (q v : X → ℝ)
    (mv : Measurable v) (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x)
    (a K e : Fin n → ℝ) (g : ℝ → Fin n → ℝ) (B : ℝ → ℝ)
    {c C L R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4)
    (budget : ∑ j, e j ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (pres : ∀ s ∈ Set.Ioc (0:ℝ) 1, MeasurePreserving swap (ρ s) (ρ s))
    (nq : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∫ x, q x ∂ρ s = 1)
    (nv : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∫ x, v x ∂ρ s = 1)
    (ac : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ᵐ x ∂ρ s, 0 < q x → 0 < v x)
    (ik : ∀ s ∈ Set.Ioc (0:ℝ) 1, Integrable (fun x => q x * Real.log (q x / v x)) (ρ s))
    (kl : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ x, q x * Real.log (q x/v x) ∂ρ s) ≤ L)
    (factor : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ x, overlap v swap x ∂ρ s) = ∏ j, g s j)
    (hg : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, 0 ≤ g s j)
    (φ : Fin n → ℝ → ℝ)
    (hiP : ∀ s ∈ Set.Ioc (0:ℝ) 1, IntegrableOn (poissonDensity s) (Set.Icc (-Real.pi) Real.pi))
    (hnP : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ t in Set.Icc (-Real.pi) Real.pi, poissonDensity s t) = 1)
    (hiφ : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, IntegrableOn
      (fun t => φ j t * poissonDensity s t) (Set.Icc (-Real.pi) Real.pi))
    (mean : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, g s j =
      ∫ t in Set.Icc (-Real.pi) Real.pi, φ j t * poissonDensity s t)
    (gap : ∀ j, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      c*a j*min 1 ((K j)^2*t^2) - e j ≤ 1-φ j t)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1, |B s|^2 ≤ ∫ x, overlap q swap x ∂ρ s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/(c*(1/(20*Real.pi))))^(1/4 : ℝ) := by
  apply coupled_integral ρ swap inv q v mv hq hv a K e g B
    (by positivity) hC hl ha (fun j => zero_le_one.trans (hk j)) hr eq budget hi
    pres nq nv ac ik kl factor hg _ hz
  intro s hs j
  rw [mean s hs j, mul_right_comm c]
  exact poisson_average_gap hs.1 hs.2 (hk j) (mul_nonneg hc.le (ha j)) (φ j)
    (hiP s hs) (hnP s hs) (hiφ s hs j) (gap j)

#print axioms poisson_correlation_integral

theorem poisson_den_pos {r : ℝ} (hr : 0 < r) (hu : r < 1) (t : ℝ) :
    0 < (1-r)^2+2*r*(1-Real.cos t) :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hu))
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))

theorem poisson_cont {s : ℝ} (hs : 0 < s) : Continuous (poissonDensity s) := by
  have hr : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold poissonDensity
  apply Continuous.div continuous_const (by fun_prop)
  intro t
  exact (mul_pos (by positivity) (poisson_den_pos (Real.exp_pos _) hr t)).ne'

def poissonPrimitive (r t : ℝ) :=
  (t + 2 * Real.arctan (r*Real.sin t / (1-r*Real.cos t)))/(2*Real.pi)

theorem poisson_derivative {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (poissonPrimitive (Real.exp (-s))) (poissonDensity s t) t := by
  let r := Real.exp (-s)
  have hr : 0 < r := Real.exp_pos _
  have hu : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb : 0 < 1-r*Real.cos t := by nlinarith [Real.cos_le_one t]
  have h := ((hasDerivAt_id' t).add
    (((((Real.hasDerivAt_sin t).const_mul r).div
      ((hasDerivAt_const t (1:ℝ)).sub ((Real.hasDerivAt_cos t).const_mul r))
        hb.ne').arctan).const_mul 2)).div_const (2*Real.pi)
  convert h using 1
  change (1-r^2)/(2*Real.pi*((1-r)^2+2*r*(1-Real.cos t))) = _
  have hd := poisson_den_pos hr hu t
  have he : 1 + (r * Real.sin t / (1-r*Real.cos t))^2 =
      ((1-r)^2+2*r*(1-Real.cos t))/(1-r*Real.cos t)^2 := by
    rw [div_pow, mul_pow, Real.sin_sq]
    field_simp
    ring
  rw [he]
  field_simp
  rw [← pow_two (r * Real.sin t), mul_pow r, Real.sin_sq]
  ring

theorem poisson_normalized {s : ℝ} (hs : 0 < s) :
    (∫ t in Set.Icc (-Real.pi) Real.pi, poissonDensity s t) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => poisson_derivative hs t) ((poisson_cont hs).intervalIntegrable _ _)]
  simp [poissonPrimitive]
  field_simp
  ring

def angleMeasure (s : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-Real.pi) Real.pi)).withDensity
    (fun t => ENNReal.ofReal (poissonDensity s t))

theorem poisson_positive {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < poissonDensity s t := by
  have hr := Real.exp_pos (-s)
  have hu : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (by nlinarith : 0 < 1-Real.exp (-s)^2)
    (mul_pos (by positivity) (poisson_den_pos hr hu t))

theorem angle_probability {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (angleMeasure s) := by
  constructor
  unfold angleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((poisson_cont hs).integrableOn_Icc)
      (Filter.Eventually.of_forall fun t => (poisson_positive hs t).le),
    poisson_normalized hs, ENNReal.ofReal_one]

theorem angle_reflection {s : ℝ} (hs : 0 < s) :
    MeasurePreserving Neg.neg (angleMeasure s) (angleMeasure s) := by
  let I := Set.Icc (-Real.pi) Real.pi
  have hi : Neg.neg ⁻¹' I = I := by
    ext t
    change (-Real.pi ≤ -t ∧ -t ≤ Real.pi) ↔ (-Real.pi ≤ t ∧ t ≤ Real.pi)
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have hp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := I) measurableSet_Icc
  rw [hi] at hp
  refine ⟨hp.measurable, ?_⟩
  ext B hb
  rw [Measure.map_apply hp.measurable hb]
  unfold angleMeasure
  rw [withDensity_apply _ (hp.measurable hb), withDensity_apply _ hb]
  have h := setLIntegral_map (μ := volume.restrict I) hb
    ((poisson_cont hs).measurable.ennreal_ofReal) hp.measurable
  rw [hp.map_eq] at h
  simpa only [poissonDensity, Real.cos_neg, I] using h.symm

def angleLaw (n : ℕ) (s : ℝ) := Measure.pi (fun _ : Fin n => angleMeasure s)

theorem angle_law_probability (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (angleLaw n s) := by
  letI := angle_probability hs
  unfold angleLaw
  infer_instance

theorem angle_law_reflection (n : ℕ) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving Neg.neg (angleLaw n s) (angleLaw n s) := by
  letI := angle_probability hs
  exact measurePreserving_pi (fun _ : Fin n => angleMeasure s)
    (fun _ : Fin n => angleMeasure s) (f := fun _ => Neg.neg) (fun _ => angle_reflection hs)

variable {n : ℕ}
def spin (t : Fin n → ℝ) (y : Fin n → ℂ) (j : Fin n) :=
  Complex.exp (t j * Complex.I) * y j

theorem spin_cancel (t : Fin n → ℝ) (y : Fin n → ℂ) : spin (-t) (spin t y) = y := by
  funext j
  simp only [spin, Pi.neg_apply, Complex.ofReal_neg, neg_mul, ← mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

abbrev PairSpace (n : ℕ) := (Fin n → ℂ) × (Fin n → ℝ)
def exchange (z : PairSpace n) : PairSpace n := (spin z.2 z.1, -z.2)

theorem exchange_involutive : Function.Involutive (exchange (n := n)) := by
  rintro ⟨y,t⟩
  simp [exchange,spin_cancel]

theorem exchange_measurable : Measurable (exchange (n := n)) := by
  apply Continuous.measurable
  unfold exchange spin
  fun_prop

def exchangeEquiv (n : ℕ) : PairSpace n ≃ᵐ PairSpace n where
  toFun := exchange
  invFun := exchange
  left_inv := exchange_involutive
  right_inv := exchange_involutive
  measurable_toFun := exchange_measurable
  measurable_invFun := exchange_measurable

theorem exchange_preserves (ν : Measure (Fin n → ℂ)) [IsFiniteMeasure ν]
    (rot : ∀ t, MeasurePreserving (spin t) ν ν) {s : ℝ} (hs : 0 < s) :
    MeasurePreserving (exchangeEquiv n) (ν.prod (angleLaw n s)) (ν.prod (angleLaw n s)) := by
  letI := angle_law_probability n hs
  refine ⟨exchange_measurable, ?_⟩
  ext B hb
  change Measure.map exchange _ B = _
  rw [Measure.map_apply exchange_measurable hb,
    Measure.prod_apply_symm (exchange_measurable hb), Measure.prod_apply_symm hb]
  have he := angle_law_reflection n hs
  have hf : Measurable (fun t => ν ((fun y => (y,t)) ⁻¹' B)) :=
    measurable_measure_prodMk_right hb
  conv_rhs => rw [← he.map_eq, lintegral_map hf he.measurable]
  apply lintegral_congr
  intro t
  have hB := (measurable_id.prodMk (measurable_const (a := -t))) hb
  exact (rot t).measure_preimage hB.nullMeasurableSet

def paired (ν : Measure (Fin n → ℂ)) (s : ℝ) := ν.prod (angleLaw n s)

theorem paired_fst (ν : Measure (Fin n → ℂ)) [IsFiniteMeasure ν] {s : ℝ} (hs : 0 < s) :
    MeasurePreserving Prod.fst (paired ν s) ν := by
  letI := angle_law_probability n hs
  exact ⟨measurable_fst, by simp [paired]⟩

theorem paired_integral (ν : Measure (Fin n → ℂ)) [IsFiniteMeasure ν] {s : ℝ}
    (hs : 0 < s) (f : (Fin n → ℂ) → ℝ) :
    (∫ x, f x.1 ∂paired ν s) = ∫ y, f y ∂ν := by
  letI := angle_law_probability n hs
  simp [paired, integral_fun_fst, measureReal_def]

theorem disk_correlation (ν : Measure (Fin n → ℂ)) [IsFiniteMeasure ν]
    (rot : ∀ t, MeasurePreserving (spin t) ν ν)
    (q v : (Fin n → ℂ) → ℝ) (mv : Measurable v) (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x)
    (a K e : Fin n → ℝ) (g : ℝ → Fin n → ℝ) (B : ℝ → ℝ)
    {c C L R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4)
    (budget : ∑ j, e j ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (nq : ∫ x, q x ∂ν = 1) (nv : ∫ x, v x ∂ν = 1)
    (ac : ∀ᵐ x ∂ν, 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) ν)
    (kl : (∫ x, q x * Real.log (q x/v x) ∂ν) ≤ L)
    (factor : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      (∫ x, overlap (v ∘ Prod.fst) (exchangeEquiv n) x ∂paired ν s) = ∏ j, g s j)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ j t, 0 ≤ φ j t)
    (hiφ : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, IntegrableOn
      (fun t => φ j t * poissonDensity s t) (Set.Icc (-Real.pi) Real.pi))
    (mean : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, g s j =
      ∫ t in Set.Icc (-Real.pi) Real.pi, φ j t * poissonDensity s t)
    (gap : ∀ j, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      c*a j*min 1 ((K j)^2*t^2) - e j ≤ 1-φ j t)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      |B s|^2 ≤ ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired ν s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/(c*(1/(20*Real.pi))))^(1/4 : ℝ) := by
  refine poisson_correlation_integral (paired ν) (exchangeEquiv n) exchange_involutive
    (q ∘ Prod.fst) (v ∘ Prod.fst) (mv.comp measurable_fst) (fun x => hq _) (fun x => hv _)
    a K e g B hc hC hl ha hk hr eq budget hi (fun s hs => exchange_preserves ν rot hs.1)
    (fun s hs => (paired_integral ν hs.1 q).trans nq)
    (fun s hs => (paired_integral ν hs.1 v).trans nv)
    ?_ ?_ ?_ factor ?_ φ (fun s hs => (poisson_cont hs.1).integrableOn_Icc)
    (fun s hs => poisson_normalized hs.1) hiφ mean gap hz
  · intro s hs
    exact (paired_fst ν hs.1).quasiMeasurePreserving.ae ac
  · intro s hs
    exact ((paired_fst ν hs.1).integrable_comp ik.aestronglyMeasurable).mpr ik
  · intro s hs
    exact (paired_integral ν hs.1 (fun x => q x * Real.log (q x/v x))).le.trans kl
  intro s hs j
  rw [mean s hs j]
  exact integral_nonneg fun t => mul_nonneg (hφ j t) (poisson_positive hs.1 t).le
#print axioms poisson_den_pos
#print axioms poisson_cont
#print axioms poisson_derivative
#print axioms poisson_normalized
#print axioms poisson_positive
#print axioms angle_probability
#print axioms angle_reflection
#print axioms angle_law_probability
#print axioms angle_law_reflection
#print axioms spin_cancel
#print axioms exchange_involutive
#print axioms exchange_measurable
#print axioms exchange_preserves
#print axioms paired_fst
#print axioms paired_integral
#print axioms disk_correlation
end Helson

namespace Helson
open MeasureTheory Set
open scoped ENNReal Real

def diskArea : Measure ℂ := volume.restrict (Metric.closedBall 0 1)

theorem disk_radius :
    Measure.map (fun z : ℂ => ‖z‖^2) diskArea =
      ENNReal.ofReal Real.pi • (volume.restrict (Icc (0:ℝ) 1)) := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr
    (measure_closedBall_lt_top.ne)
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  unfold diskArea
  rw [Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop))]
  by_cases ha : a < 0
  · have h1 : (fun z : ℂ => ‖z‖^2) ⁻¹' Iic a = ∅ :=
      by ext z; change ‖z‖^2 ≤ a ↔ False; exact iff_false_intro (not_le.mpr (ha.trans_le (sq_nonneg ‖z‖)))
    have h2 : Iic a ∩ Icc (0:ℝ) 1 = ∅ :=
      by ext x; change (x ≤ a ∧ 0 ≤ x ∧ x ≤ 1) ↔ False; exact iff_false_intro (fun hx => (not_le.mpr ha) (hx.2.1.trans hx.1))
    simp [h1,h2]
  have hm : 0 ≤ min a 1 := le_min (le_of_not_gt ha) zero_le_one
  have h1 : (fun z : ℂ => ‖z‖^2) ⁻¹' Iic a ∩ Metric.closedBall 0 1 =
      Metric.closedBall 0 (Real.sqrt (min a 1)) := by
    ext z
    simp only [mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg z) hm, le_min_iff]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨h, by nlinarith [norm_nonneg z]⟩
    rintro ⟨h,k⟩
    exact ⟨h, by nlinarith⟩
  have h2 : Iic a ∩ Icc (0:ℝ) 1 = Icc 0 (min a 1) := by
    ext x
    simp only [mem_inter_iff,Set.mem_Iic,Set.mem_Icc,le_min_iff]
    tauto
  rw [h1,h2,Complex.volume_closedBall, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hm, mul_comm]
  simp [← NNReal.coe_real_pi]

def radialWeight (p t : ℝ) := (p-1)/π * (1-t)^(p-2)
def bergman (p : ℝ) : Measure ℂ :=
  diskArea.withDensity fun z => ENNReal.ofReal (radialWeight p (‖z‖^2))

theorem weight_meas (p : ℝ) : Measurable (radialWeight p) := by
  unfold radialWeight
  fun_prop

theorem weight_mass {p : ℝ} (hp : 1 < p) :
    (∫ t in Icc (0:ℝ) 1, radialWeight p t) = 1/π := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold radialWeight
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(p-2)) 1,
      sub_self, sub_zero, integral_rpow (Or.inl (by linarith : -1 < p-2)),
      Real.one_rpow, Real.zero_rpow (by linarith : p-2+1 ≠ 0), sub_zero]
  have ht : 0 < p-1 := by linarith
  rw [show p-2+1 = p-1 by ring]
  field_simp
  ring

theorem bergman_mass {p : ℝ} (hp : 1 < p) :
    (∫ z, radialWeight p (‖z‖^2) ∂diskArea) = 1 := by
  rw [← integral_map (by fun_prop : AEMeasurable (fun z : ℂ => ‖z‖^2) diskArea)
    (weight_meas p).aestronglyMeasurable, disk_radius, integral_smul_measure,
    weight_mass hp, smul_eq_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp

theorem bergman_probability {p : ℝ} (hp : 1 < p) : IsProbabilityMeasure (bergman p) := by
  have hi : Integrable (fun z : ℂ => radialWeight p (‖z‖^2)) diskArea := by
    by_contra hn
    have h := bergman_mass hp
    rw [integral_undef hn] at h
    norm_num at h
  have hn : 0 ≤ᵐ[diskArea] (fun z : ℂ => radialWeight p (‖z‖^2)) := by
    unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have ha : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hp.le) Real.pi_pos.le) (Real.rpow_nonneg ha _)
  constructor
  unfold bergman
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, bergman_mass hp, ENNReal.ofReal_one]

def turn (t : ℝ) (z : ℂ) := Complex.exp (t * Complex.I) * z

theorem turn_norm (t : ℝ) (z : ℂ) : ‖turn t z‖ = ‖z‖ := by
  simp [turn, norm_mul, Complex.norm_exp_ofReal_mul_I]

theorem turn_area (t : ℝ) : MeasurePreserving (turn t) diskArea diskArea := by
  let a := Circle.exp t
  have h : MeasurePreserving (turn t) volume volume := (rotation a).measurePreserving
  have he : (turn t) ⁻¹' Metric.closedBall (0 : ℂ) 1 = Metric.closedBall 0 1 := by
    ext z
    simp [Metric.mem_closedBall, turn_norm]
  have hi := h.restrict_preimage (s := Metric.closedBall (0:ℂ) 1) Metric.isClosed_closedBall.measurableSet
  rw [he] at hi
  exact hi

theorem turn_bergman (p t : ℝ) : MeasurePreserving (turn t) (bergman p) (bergman p) := by
  have h := turn_area t
  refine ⟨h.measurable, ?_⟩
  ext B hb
  rw [Measure.map_apply h.measurable hb]
  unfold bergman
  rw [withDensity_apply _ (h.measurable hb), withDensity_apply _ hb]
  have g : Measurable (fun z : ℂ => ENNReal.ofReal (radialWeight p (‖z‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable (fun z : ℂ => ‖z‖^2))).ennreal_ofReal
  have he := setLIntegral_map (μ := diskArea) hb g h.measurable
  rw [h.map_eq] at he
  simpa only [turn_norm] using he.symm

theorem diskArea_open : diskArea = volume.restrict (Metric.ball (0:ℂ) 1) := by
  symm
  apply Measure.restrict_congr_set
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall _
    Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [Complex.volume_closedBall, Complex.volume_ball]

def bergmanLaw (n : ℕ) (p : ℝ) := Measure.pi (fun _ : Fin n => bergman p)

theorem bergman_law_probability (n : ℕ) {p : ℝ} (hp : 1 < p) :
    IsProbabilityMeasure (bergmanLaw n p) := by
  letI := bergman_probability hp
  unfold bergmanLaw
  infer_instance
theorem spin_bergman {n : ℕ} {p : ℝ} (hp : 1 < p) (t : Fin n → ℝ) :
    MeasurePreserving (spin t) (bergmanLaw n p) (bergmanLaw n p) := by
  letI := bergman_probability hp
  exact measurePreserving_pi (fun _ : Fin n => bergman p) (fun _ : Fin n => bergman p)
    (f := fun j => turn (t j)) (fun j => turn_bergman p (t j))

theorem bergman_exchange {n : ℕ} {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    MeasurePreserving (exchangeEquiv n) (paired (bergmanLaw n p) s) (paired (bergmanLaw n p) s) := by
  letI := bergman_law_probability n hp
  exact exchange_preserves _ (spin_bergman hp) hs

theorem bergman_correlation {n : ℕ} {p : ℝ} (hp : 1 < p)
    (q v : (Fin n → ℂ) → ℝ) (mv : Measurable v) (hq : ∀ x, 0 ≤ q x) (hv : ∀ x, 0 ≤ v x)
    (a K e : Fin n → ℝ) (g : ℝ → Fin n → ℝ) (B : ℝ → ℝ)
    {c C L R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4)
    (budget : ∑ j, e j ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (nq : ∫ x, q x ∂(bergmanLaw n p) = 1) (nv : ∫ x, v x ∂(bergmanLaw n p) = 1)
    (ac : ∀ᵐ x ∂(bergmanLaw n p), 0 < q x → 0 < v x)
    (ik : Integrable (fun x => q x * Real.log (q x / v x)) (bergmanLaw n p))
    (kl : (∫ x, q x * Real.log (q x/v x) ∂(bergmanLaw n p)) ≤ L)
    (factor : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      (∫ x, overlap (v ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) = ∏ j, g s j)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ j t, 0 ≤ φ j t)
    (hiφ : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, IntegrableOn
      (fun t => φ j t * poissonDensity s t) (Set.Icc (-Real.pi) Real.pi))
    (mean : ∀ s ∈ Set.Ioc (0:ℝ) 1, ∀ j, g s j =
      ∫ t in Set.Icc (-Real.pi) Real.pi, φ j t * poissonDensity s t)
    (gap : ∀ j, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      c*a j*min 1 ((K j)^2*t^2) - e j ≤ 1-φ j t)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      |B s|^2 ≤ ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/(c*(1/(20*Real.pi))))^(1/4 : ℝ) := by
  letI := bergman_law_probability n hp
  exact disk_correlation (bergmanLaw n p) (spin_bergman hp) q v mv hq hv a K e g B
    hc hC hl ha hk hr eq budget hi nq nv ac ik kl factor φ hφ hiφ mean gap hz
#print axioms disk_radius
#print axioms weight_meas
#print axioms weight_mass
#print axioms bergman_mass
#print axioms bergman_probability
#print axioms turn_norm
#print axioms turn_area
#print axioms turn_bergman
#print axioms diskArea_open
#print axioms bergman_law_probability
#print axioms spin_bergman
#print axioms bergman_exchange
#print axioms bergman_correlation
end Helson
