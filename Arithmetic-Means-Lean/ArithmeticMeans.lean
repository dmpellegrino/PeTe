import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Finset Topology
namespace ArithmeticMeans
noncomputable section
-- Index n represents the (n+1)-st entry of the manuscript.
def C (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range (n+1), x i) / (n+1 : ℝ)
def T (y : ℕ → ℝ) (n : ℕ) := C y n - y (n+1)
def inv (y : ℕ → ℝ) (n : ℕ) := (n+1 : ℝ) * (y n - y (n+1))
def Tail (x y : ℕ → ℝ) : Prop :=
  ∀ n, HasSum (fun i : ℕ => x (n+i) / ((n+i : ℕ) + 1 : ℝ)) (y n)

theorem inv_nonneg {y : ℕ → ℝ} (h : Antitone y) (n : ℕ) : 0 ≤ inv y n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (h (Nat.le_succ n)))

theorem reduction (y : ℕ → ℝ) : C (inv y) = T y := by
  have aux (n : ℕ) : ∑ i ∈ range n, inv y i =
      (∑ i ∈ range n, y i) - n * y n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, ih, inv, Nat.cast_succ]
      ring
  funext n
  unfold T C
  rw [aux, Nat.cast_succ]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem tail_inv {y : ℕ → ℝ} (hy : Antitone y) (h : Tendsto y atTop (𝓝 0)) : Tail (inv y) y := by
  intro n
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => div_nonneg (inv_nonneg hy (n+i)) (by positivity)) _).2 ?_
  have e (i : ℕ) : inv y (n+i) / ((n+i : ℕ)+1 : ℝ) = y (n+i) - y (n+(i+1)) := by
    unfold inv
    rw [← Nat.add_assoc]
    field_simp
  simp_rw [e]
  have l : Tendsto (fun i => y (n+i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using h.comp (tendsto_add_atTop_nat n)
  have a (m : ℕ) := sum_range_sub' (fun i => y (n+i)) m
  simp only [Nat.add_zero] at a
  simp_rw [a]
  simpa using (tendsto_const_nhds (x := y n)).sub l

theorem recover {x y : ℕ → ℝ} (h : Tail x y) : x = inv y := by
  funext n
  have a := (hasSum_nat_add_iff' 1).2 (h n)
  simp only [sum_range_one, Nat.add_zero] at a
  have b : y n - x n / (n+1 : ℝ) = y (n+1) := by
    apply a.unique
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (n+1)
  unfold inv
  rw [← b, sub_sub_cancel]
  field_simp

theorem cone_direction {x y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (h : Tail x y) :
    Antitone y ∧ C x = T y := by
  rw [recover h] at hx ⊢
  refine ⟨antitone_nat_of_succ_le (fun n => ?_), reduction y⟩
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hx n) (by positivity : (0:ℝ) < n+1))

theorem mean_step (y : ℕ → ℝ) (n : ℕ) :
    (n+2 : ℝ) * C y (n+1) = (n+1 : ℝ) * C y n + y (n+1) := by
  unfold C
  rw [sum_range_succ, Nat.cast_succ, show (n : ℝ)+2 = n+1+1 by ring]
  field_simp

theorem ratio_step (y : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (ht : y (n+1) = C y n * (1-t)) :
    C y (n+1) = C y n * (1-t/(n+2 : ℝ)) := by
  have a := mean_step y n
  rw [ht] at a
  field_simp
  linarith

theorem admissible {s t u k : ℝ} (hs : 0 < s) (hk : 0 < k) (ht : t < k) :
    s * (1-t/k) * (1-u) ≤ s * (1-t) ↔ (k-1)*t/(k-t) ≤ u := by
  rw [mul_assoc, mul_le_mul_iff_right₀ hs, div_le_iff₀ (sub_pos.mpr ht)]
  field_simp
  constructor <;> intro h <;> linarith

def Cone (p : ℝ) (y : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ y n) ∧ Antitone y ∧ Summable (fun n => |y n| ^ p)

theorem cone_null {p : ℝ} (hp : 0 < p) {y : ℕ → ℝ} (hy : Cone p y) :
    Tendsto y atTop (𝓝 0) := by
  have h := (Real.continuous_rpow_const ((inv_pos.mpr hp).le) :
    Continuous (fun a : ℝ => a ^ p⁻¹)).continuousAt.tendsto.comp hy.2.2.tendsto_atTop_zero
  simpa only [Function.comp_def, Real.rpow_rpow_inv (hy.1 _) hp.ne',
    Real.zero_rpow (inv_ne_zero hp.ne'), abs_of_nonneg (hy.1 _)] using h

theorem tail_nonneg {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (h : Tail x y) (n : ℕ) :
    0 ≤ y n := (h n).nonneg (fun i => div_nonneg (hx _) (by positivity))

theorem cone_iff {p : ℝ} (hp : 0 < p) (y : ℕ → ℝ) :
    Cone p y ↔ Summable (fun n => |y n| ^ p) ∧
      ∃ x, (∀ n, 0 ≤ x n) ∧ Tail x y ∧ C x = T y := by
  constructor
  · intro h
    exact ⟨h.2.2, inv y, inv_nonneg h.2.1, tail_inv h.2.1 (cone_null hp h), reduction y⟩
  · rintro ⟨hs,x,hx,h,_⟩
    exact ⟨tail_nonneg hx h, (cone_direction hx h).1, hs⟩

theorem comparison_iff {p : ℝ} (hp : 0 < p) (P : (ℕ → ℝ) → (ℕ → ℝ) → Prop) :
    (∀ x y, (∀ n, 0 ≤ x n) → Tail x y → Summable (fun n => |y n| ^ p) → P (C x) y) ↔
    (∀ y, Cone p y → P (T y) y) := by
  constructor
  · intro h y hy
    obtain ⟨hs,x,hx,ht,he⟩ := (cone_iff hp y).mp hy
    rw [← he]
    exact h x y hx ht hs
  · intro h x y hx ht hs
    rw [(cone_direction hx ht).2]
    exact h y ⟨tail_nonneg hx ht, (cone_direction hx ht).1, hs⟩


def cut (y : ℕ → ℝ) (N i : ℕ) := if i < N then y i else 0

theorem cut_cone {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (N : ℕ) : Cone p (cut y N) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · unfold cut
    split
    · exact hy.1 i
    · exact le_rfl
  · unfold cut
    split
    · next hj => rw [if_pos (lt_of_le_of_lt hij hj)]; exact hy.2.1 hij
    · split
      · exact hy.1 i
      · exact le_rfl
  · exact Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (abs_nonneg _) _)
      (fun i => by
        unfold cut
        split
        · exact le_rfl
        · next h =>
          by_cases hp : p = 0
          · simp [hp]
          · rw [abs_zero, Real.zero_rpow hp]
            exact Real.rpow_nonneg (abs_nonneg _) _) hy.2.2

theorem cut_agrees (y : ℕ → ℝ) {N n : ℕ} (hn : n+1 < N) :
    T (cut y N) n = T y n := by
  have h : C (cut y N) n = C y n := by
    unfold C
    congr 1
    exact sum_congr rfl fun i hi => if_pos (lt_trans (mem_range.mp hi) hn)
  unfold T
  rw [h, cut, if_pos hn]


def Bound (p K : ℝ) (z y : ℕ → ℝ) : Prop :=
  Summable (fun i => |z i| ^ p) ∧
  (∑' i, |z i| ^ p) ≤ K * ∑' i, |y i| ^ p

theorem finite_test {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (hf : ∀ y, Cone p y → (∃ N, ∀ i ≥ N, y i = 0) → Bound p K (T y) y)
    (y : ℕ → ℝ) (hy : Cone p y) : Bound p K (T y) y := by
  have pos (i : ℕ) := Real.rpow_nonneg (abs_nonneg (T y i)) p
  have aux (m : ℕ) : ∑ i ∈ range m, |T y i| ^ p ≤ K * ∑' i, |y i| ^ p := by
    let z := cut y (m+1)
    have hz : Cone p z := cut_cone hy _
    have b := hf z hz ⟨m+1, fun i hi => if_neg (not_lt.mpr hi)⟩
    calc
      _ = ∑ i ∈ range m, |T z i| ^ p := by
        apply sum_congr rfl
        intro i hi
        rw [show T z i = T y i from cut_agrees y (Nat.succ_lt_succ (mem_range.mp hi))]
      _ ≤ ∑' i, |T z i| ^ p := b.1.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ _ := b.2.trans (mul_le_mul_of_nonneg_left (hz.2.2.tsum_le_tsum (fun i => by
        dsimp [z, cut]
        split
        · exact le_rfl
        · rw [abs_zero, Real.zero_rpow hp.ne']
          exact Real.rpow_nonneg (abs_nonneg _) _) hy.2.2) hK)
  have hs := summable_of_sum_range_le pos aux
  exact ⟨hs, le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall aux)⟩

theorem sharp_reduction {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) :
    (∀ x y, (∀ n, 0 ≤ x n) → Tail x y → Summable (fun i => |y i| ^ p) → Bound p K (C x) y) ↔
    (∀ y, Cone p y → (∃ N, ∀ i ≥ N, y i = 0) → Bound p K (T y) y) := by
  rw [comparison_iff hp (Bound p K)]
  exact ⟨fun h y hy _ => h y hy, finite_test hp hK⟩

def Acoeff (p : ℝ) := p ^ (2-p : ℝ) / (p-1)
def M (p : ℝ) := 1 / (p-1)
def Phi (p u : ℝ) := (p-1) / p^2 * (u ^ p - ((p-u)/(p-1)) ^ p)
def U (p : ℝ) (y : ℕ → ℝ) (n : ℕ) := p * (1-y (n+1)/C y n)

theorem coeff_eq {p : ℝ} (hp : 1 < p) :
    Acoeff p * ((p-1)/p^2) = 1 / p ^ p := by
  have h : 0 < p := by linarith
  have h' : 0 < p-1 := by linarith
  unfold Acoeff
  rw [Real.rpow_sub h, Real.rpow_two]
  field_simp

theorem phi_scalar {p s u : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hu : 0 ≤ u) (h : u ≤ p) :
    Acoeff p * (s ^ p * Phi p u) =
      (s*u/p) ^ p - M p ^ p * (s*(1-u/p)) ^ p := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have e : 1-u/p = (p-u)/p := by field_simp
  unfold Phi M
  rw [e, Real.div_rpow (mul_nonneg hs hu) h0.le, Real.mul_rpow hs hu,
    Real.div_rpow (sub_nonneg.mpr h) h1.le, Real.div_rpow zero_le_one h1.le,
    Real.one_rpow, Real.mul_rpow hs (div_nonneg (sub_nonneg.mpr h) h0.le),
    Real.div_rpow (sub_nonneg.mpr h) h0.le]
  have c := coeff_eq hp
  rw [show ∀ a b c d : ℝ, a * (b * (c*d)) = (a*c)*b*d by intros; ring, c]
  ring

theorem mean_bounds {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (n : ℕ) :
    0 < C y n ∧ y (n+1) ≤ C y n := by
  have hn : (0 : ℝ) < n+1 := by positivity
  unfold C
  constructor
  · apply div_pos _ hn
    exact sum_pos' (fun i _ => hy.1 i) ⟨0, mem_range.mpr (Nat.succ_pos _), by rw [h]; norm_num⟩
  · rw [le_div_iff₀ hn, mul_comm]
    simpa using sum_le_sum (s := range (n+1)) (f := fun _ => y (n+1)) (g := y)
      (fun i hi => hy.2.1 (mem_range.mp hi).le)

theorem phi_coord {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (n : ℕ) :
    Acoeff p * (C y n ^ p * Phi p (U p y n)) =
      |T y n| ^ p - M p ^ p * |y (n+1)| ^ p := by
  obtain ⟨hs,hl⟩ := mean_bounds hy h n
  have h0 : 0 < p := by linarith
  have hu : 0 ≤ U p y n := mul_nonneg h0.le (sub_nonneg.mpr ((div_le_one hs).mpr hl))
  have hub : U p y n ≤ p := mul_le_of_le_one_right h0.le
    (sub_le_self _ (div_nonneg (hy.1 _) hs.le))
  rw [phi_scalar hp hs.le hu hub, abs_of_nonneg (show 0 ≤ T y n from sub_nonneg.mpr hl),
    abs_of_nonneg (hy.1 _)]
  have e : C y n * U p y n / p = T y n := by unfold U T; field_simp
  have f : C y n * (1-U p y n/p) = y (n+1) := by unfold U; field_simp; ring
  rw [e,f]


theorem coeff_pos {p : ℝ} (hp : 1 < p) : 0 < Acoeff p := by
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)

theorem fundamental {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1)
    (ht : Summable (fun n => |T y n| ^ p)) :
    HasSum (fun n => C y n ^ p * Phi p (U p y n))
      (((∑' n, |T y n| ^ p) - M p ^ p * ∑' n, |y n| ^ p) / Acoeff p +
        M p ^ p / Acoeff p) := by
  have hs := (hasSum_nat_add_iff' 1).2 hy.2.2.hasSum
  simp only [sum_range_one, h, abs_one, Real.one_rpow] at hs
  have d := (ht.hasSum.sub (hs.mul_left (M p ^ p))).div_const (Acoeff p)
  have ha := (coeff_pos hp).ne'
  have he (n : ℕ) : (|T y n| ^ p - M p ^ p * |y (n+1)| ^ p) / Acoeff p =
      C y n ^ p * Phi p (U p y n) := by
    rw [← phi_coord hp hy h n, mul_div_cancel_left₀ _ ha]
  simp only [he] at d
  rw [mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm, add_div] at d
  exact d

theorem strict_criterion {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1)
    (ht : Summable (fun n => |T y n| ^ p)) :
    M p ^ p * (∑' n, |y n| ^ p) < (∑' n, |T y n| ^ p) ↔
    M p ^ p / Acoeff p < ∑' n, C y n ^ p * Phi p (U p y n) := by
  rw [(fundamental hp hy h ht).tsum_eq, lt_add_iff_pos_left, div_pos_iff_of_pos_right (coeff_pos hp),
    sub_pos]


theorem endpoint_eq {a b : ℝ} (hab : a < b) {D V : ℝ → ℝ}
    (hd : ContinuousWithinAt D (Set.Icc a b) b)
    (hv : MonotoneOn V (Set.Icc a b)) (hle : V b ≤ D b)
    (he : ∀ p ∈ Set.Ico a b, D p = V p) : D b = V b := by
  have hs : Set.Ico a b ⊆ Set.Icc a b := Set.Ico_subset_Icc_self
  have hc : b ∈ closure (Set.Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  haveI : NeBot (𝓝[Set.Ico a b] b) := mem_closure_iff_nhdsWithin_neBot.mp hc
  apply le_antisymm _ hle
  apply le_of_tendsto (hd.mono hs)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [he x hx]
  exact hv (hs hx) ⟨hab.le, le_rfl⟩ hx.2.le


theorem root_error {p q d e c : ℝ} {I : Set ℝ} (hp : p ∈ I) (hq : q ∈ I) {D H : ℝ → ℝ}
    (hc : 0 < c) (hr : D q = H q) (hd : d ≤ D p) (he : D p ≤ e)
    (hD : MonotoneOn D I)
    (hH : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → c * (y-x) ≤ H x - H y) :
    |p-q| ≤ max (H p-d) (e-H p) / c := by
  rw [le_div_iff₀ hc]
  rcases le_total p q with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply le_trans _ (le_max_left _ _)
    linarith [hD hp hq h, hH p hp q hq h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_max_right _ _)
    linarith [hD hq hp h, hH q hq p hp h]

def spike (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem spike_mass {p : ℝ} (hp : 0 < p) :
    HasSum (fun n => |spike n| ^ p) 1 := by
  simpa [spike, apply_ite, Real.zero_rpow hp.ne'] using
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))

theorem spike_cone {p : ℝ} (hp : 0 < p) : Cone p spike := by
  refine ⟨fun i => ?_, antitone_nat_of_succ_le (fun i => ?_), (spike_mass hp).summable⟩
  · unfold spike
    split <;> norm_num
  · simp [spike]
    split <;> norm_num

theorem spike_image (n : ℕ) : T spike n = 1 / (n+1 : ℝ) := by
  simp [T, C, spike, sum_ite_eq']

def zetaSeries (p : ℝ) := ∑' n : ℕ, 1 / (n+1 : ℝ) ^ p

theorem spike_output (p : ℝ) :
    (fun n => |T spike n| ^ p) = (fun n : ℕ => 1 / (n+1 : ℝ) ^ p) := by
  funext n
  rw [spike_image, abs_of_pos (by positivity), Real.div_rpow zero_le_one (by positivity),
    Real.one_rpow]

theorem zeta_lower {p K : ℝ} (hp : 0 < p)
    (h : ∀ y, Cone p y → Bound p K (T y) y) : zetaSeries p ≤ K := by
  have b := (h spike (spike_cone hp)).2
  rw [(spike_mass hp).tsum_eq, mul_one, spike_output] at b
  exact b

theorem zeta_original {p K : ℝ} (hp : 0 < p)
    (h : ∀ x y, (∀ n, 0 ≤ x n) → Tail x y → Summable (fun i => |y i| ^ p) →
      Bound p K (C x) y) : zetaSeries p ≤ K :=
  zeta_lower hp ((comparison_iff hp (Bound p K)).mp h)


-- A uniform prefix bound on the functional already implies output summability.
theorem output_of_prefix {p B : ℝ} (hp : 1 < p) {y : ℕ → ℝ}
    (hy : Cone p y) (h : y 0 = 1)
    (hb : ∀ N, ∑ i ∈ range N, C y i ^ p * Phi p (U p y i) ≤ B) :
    Summable (fun i => |T y i| ^ p) := by
  have hs := (hasSum_nat_add_iff' 1).2 hy.2.2.hasSum
  refine summable_of_sum_range_le (fun i => Real.rpow_nonneg (abs_nonneg _) _)
    (c := Acoeff p * B + M p ^ p * ∑' i : ℕ, |y (i+1)| ^ p) ?_
  intro N
  have he (i : ℕ) : |T y i| ^ p = Acoeff p * (C y i ^ p * Phi p (U p y i)) +
      M p ^ p * |y (i+1)| ^ p := by rw [phi_coord hp hy h, sub_add_cancel]
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hm : 0 ≤ M p := div_nonneg zero_le_one (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left (hb N) (coeff_pos hp).le)
    (mul_le_mul_of_nonneg_left (hs.summable.sum_le_tsum _ (fun i _ =>
      Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg hm _))

theorem telescope (b w g : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, w n * g n + b (n+1) * w (n+1) ≤ b n * w n) (N : ℕ) :
    ∑ i ∈ range N, w i * g i ≤ b 0 * w 0 := by
  calc
    _ ≤ ∑ i ∈ range N, (b i * w i - b (i+1) * w (i+1)) :=
      sum_le_sum fun i _ => le_sub_iff_add_le.mpr (h i)
    _ = _ := sum_range_sub' (fun i => b i * w i) N
    _ ≤ _ := sub_le_self _ (mul_nonneg (hb N) (hw N))
theorem boundary_from_steps {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ}
    (hy : Cone p y) (h : y 0 = 1) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (step : ∀ i, C y i ^ p * Phi p (U p y i) + b (i+1) * C y (i+1) ^ p ≤
      b i * C y i ^ p) :
    Summable (fun i => |T y i| ^ p) ∧
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) + Acoeff p * b 0 - M p ^ p := by
  have pref (N : ℕ) : ∑ i ∈ range N, C y i ^ p * Phi p (U p y i) ≤ b 0 := by
    simpa [show C y 0 = 1 by simp [C,h]] using
      telescope b (fun i => C y i ^ p) (fun i => Phi p (U p y i))
        (fun i => Real.rpow_nonneg (mean_bounds hy h i).1.le _) hb step N
  have ht := output_of_prefix hp hy h pref
  have a := le_of_tendsto (fundamental hp hy h ht).tendsto_sum_nat (Eventually.of_forall pref)
  rw [← add_div, div_le_iff₀ (coeff_pos hp)] at a
  exact ⟨ht, by linarith⟩

def ratio (y : ℕ → ℝ) (n : ℕ) := 1 - y (n+1) / C y n

theorem ratio_range {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (n : ℕ) :
    ratio y n ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hs,hl⟩ := mean_bounds hy h n
  exact ⟨sub_nonneg.mpr ((div_le_one hs).mpr hl), sub_le_self _ (div_nonneg (hy.1 _) hs.le)⟩

theorem ratio_formula {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (n : ℕ) :
    y (n+1) = C y n * (1-ratio y n) := by
  unfold ratio
  rw [sub_sub_cancel, mul_div_cancel₀ _ (mean_bounds hy h n).1.ne']

def Majorant (p : ℝ) (b : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ b i) ∧ ∀ (i : ℕ) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    Phi p (p*t) + b (i+1) * (1-t/(i+2 : ℝ)) ^ p ≤ b i

theorem majorant_step {p : ℝ} {b : ℕ → ℝ} (hb : Majorant p b)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (i : ℕ) :
    C y i ^ p * Phi p (U p y i) + b (i+1) * C y (i+1) ^ p ≤ b i * C y i ^ p := by
  have hs := (mean_bounds hy h i).1
  have ht := ratio_range hy h i
  have hn : 0 ≤ 1-ratio y i/(i+2 : ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity : (0:ℝ) < i+2)).mpr (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) i])
  rw [ratio_step y i _ (ratio_formula hy h i), Real.mul_rpow hs.le hn]
  have a := mul_le_mul_of_nonneg_left (hb.2 i _ ht) (Real.rpow_nonneg hs.le p)
  change C y i ^ p * Phi p (p * ratio y i) + _ ≤ _
  linarith

theorem majorant_bound {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} (hb : Majorant p b)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    Summable (fun i => |T y i| ^ p) ∧
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) + Acoeff p * b 0 - M p ^ p :=
  boundary_from_steps hp hy h b hb.1 (majorant_step hb hy h)

theorem strict_deficit {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} (hb : Majorant p b)
    (hlt : b 0 < M p ^ p / Acoeff p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    (∑' i, |T y i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  linarith [(majorant_bound hp hb hy h).2, (lt_div_iff₀ (coeff_pos hp)).mp hlt]

/-- Abel summation with the coefficient of the last difference equal to zero. -/
theorem transport_abel (f R : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, R i * f i) =
      R 0 * (∑ i ∈ range N, f i) +
      ∑ i ∈ range N, (R (i+1) - R i) *
        ((∑ j ∈ range N, f j) - ∑ j ∈ range (i+1), f j) := by
  let P (k : ℕ) := ∑ j ∈ range k, f j
  let F (k : ℕ) := R k * (P N - P k)
  have step (i : ℕ) : R i * f i = (F i - F (i+1)) +
      (R (i+1) - R i) * (P N - P (i+1)) := by
    have hP : P (i+1) = P i + f i := sum_range_succ _ _
    unfold F
    rw [hP]
    ring
  simp_rw [step]
  rw [sum_add_distrib, sum_range_sub' F]
  simp [F, P]

/-- Nondecreasing weights starting at one preserve a first strict crossing,
even for signed summands. Only the first N weights matter. -/
theorem transport_crossing {f R : ℕ → ℝ} {b : ℝ} {N : ℕ}
    (h0 : R 0 = 1) (hR : ∀ i, i+1 < N → R i ≤ R (i+1))
    (hc : b < ∑ i ∈ range N, f i)
    (hf : ∀ j < N, (∑ i ∈ range j, f i) ≤ b) :
    b < ∑ i ∈ range N, R i * f i := by
  rw [transport_abel, h0, one_mul]
  refine hc.trans_le (le_add_of_nonneg_right (sum_nonneg (fun i hi => ?_)))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (mem_range.mp hi)) with e|l
  · change i+1 = N at e
    simp [e]
  · exact mul_nonneg (sub_nonneg.mpr (hR i l))
      (sub_nonneg.mpr ((hf _ l).trans hc.le))

theorem transport_first_hit {f : ℕ → ℝ} {s b : ℝ} (hs : HasSum f s) (hb : b < s) :
    ∃ N, b < (∑ i ∈ range N, f i) ∧
      ∀ j < N, (∑ i ∈ range j, f i) ≤ b := by
  classical
  have hit : ∃ N, b < ∑ i ∈ range N, f i :=
    (hs.tendsto_sum_nat.eventually (lt_mem_nhds hb)).exists
  exact ⟨Nat.find hit, Nat.find_spec hit, fun j hj => le_of_not_gt (Nat.find_min hit hj)⟩

/-- The new series can depend on the cutoff. -/
theorem transport_series {f : ℕ → ℝ} {s b : ℝ} (hs : HasSum f s) (hb : b < s) :
    ∃ N, ∀ (R g : ℕ → ℝ) (v : ℝ),
      R 0 = 1 → (∀ i, i+1 < N → R i ≤ R (i+1)) →
      (∀ i < N, R i * f i ≤ g i) → (∀ i ≥ N, 0 ≤ g i) →
      HasSum g v → b < v := by
  obtain ⟨N,hc,hf⟩ := transport_first_hit hs hb
  refine ⟨N, fun R g v h0 hR hpre htail hv => ?_⟩
  have h₁ := transport_crossing h0 hR hc hf
  have h₂ : (∑ i ∈ range N, R i * f i) ≤ ∑ i ∈ range N, g i :=
    sum_le_sum fun i hi => hpre i (mem_range.mp hi)
  refine (h₁.trans_le h₂).trans_le (ge_of_tendsto hv.tendsto_sum_nat ?_)
  filter_upwards [eventually_ge_atTop N] with m hm
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ hi =>
    htail i (le_of_not_gt (fun h => hi (mem_range.mpr h))))


/-- Bernoulli's inequality gives the exponent comparison without differentiation. -/
theorem transport_factor {p q c : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hc : c ≤ p) :
    (1-c/p) ^ p ≤ (1-c/q) ^ q := by
  have hq := hp.trans_le hpq
  have hcp := (div_le_one hp).mpr hc
  have hcq := (div_le_one hq).mpr (hc.trans hpq)
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ -(c/q) by linarith) ((one_le_div hp).mpr hpq)
  rw [show 1 + q/p * -(c/q) = 1-c/p by field_simp; ring, ← sub_eq_add_neg] at h
  have ha := Real.rpow_le_rpow (sub_nonneg.mpr hcp) h hp.le
  rwa [← Real.rpow_mul (sub_nonneg.mpr hcq), div_mul_cancel₀ _ hp.ne'] at ha

theorem transport_ratio {p q c s t : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hc : c < p) (hs : 0 < s) (ht : 0 < t) :
    t ^ q / s ^ p ≤ (t * (1-c/q)) ^ q / (s * (1-c/p)) ^ p := by
  have ha := sub_pos.mpr ((div_lt_one hp).mpr hc)
  have hb := sub_pos.mpr ((div_lt_one (hp.trans_le hpq)).mpr (hc.trans_le hpq))
  rw [Real.mul_rpow ht.le hb.le, Real.mul_rpow hs.le ha.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = t ^ q * (1-c/p) ^ p * s ^ p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (transport_factor hp hpq hc.le) (by positivity)) (by positivity)


-- Section 4. The weight of any maximizing argument above 1/p
-- has a rational majorant whose products telescope.
theorem bellman_weight {p k t : ℝ} (hp : 0 < p) (hk : 1 < k)
    (ht : 1 / p ≤ t) (hu : t ≤ 1) :
    (1 - t / k) ^ p * (k + 1) ≤ k := by
  have h0 : 0 < k := by linarith
  have hx : 0 < 1 - t / k := sub_pos.mpr ((div_lt_one h0).mpr (hu.trans_lt hk))
  have h1 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) hp.le
  have h2 : (1 - t / k - 1) * p ≤ -(1 / k) := by
    field_simp
    linarith [(div_le_iff₀ hp).mp ht]
  rw [Real.rpow_def_of_pos hx]
  calc
    _ ≤ Real.exp (-(1/k)) * (k+1) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h1.trans h2)) (by positivity)
    _ ≤ k := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/k)) h0.le
      rw [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at h3
      linarith

def BellmanMax (p k : ℝ) (g : ℝ → ℝ) (b v : ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, g t + b * (1-t/k)^p ≤ v) ∧
  ∃ t ∈ Set.Icc (0 : ℝ) 1, 1/p ≤ t ∧ v = g t + b * (1-t/k)^p

theorem bellman_gap {p k b b' v v' : ℝ} {g : ℝ → ℝ} (hp : 0 < p) (hk : 1 < k)
    (hb : b ≤ b') (hl : BellmanMax p k g b v) (hu : BellmanMax p k g b' v') :
    v ≤ v' ∧ (v'-v) * (k+1) ≤ (b'-b) * k := by
  have h0 : 0 < k := by linarith
  constructor
  · obtain ⟨s,hs,_,he⟩ := hl.2
    have hx : 0 < 1 - s / k := sub_pos.mpr ((div_lt_one h0).mpr (hs.2.trans_lt hk))
    rw [he]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hx.le _))
      _).trans (hu.1 s hs)
  · obtain ⟨t,ht,hp',he⟩ := hu.2
    have hgap : v'-v ≤ (b'-b) * (1-t/k)^p := by
      rw [sub_mul]
      linarith [hl.1 t ht]
    calc
      _ ≤ (b'-b) * (1-t/k)^p * (k+1) :=
        mul_le_mul_of_nonneg_right hgap (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bellman_weight hp hk hp' ht.2) (sub_nonneg.mpr hb)

theorem bellman_contraction {p B c : ℝ} (hp : 0 < p) (hc : c ≤ B)
    {g : ℝ → ℝ} {d e : ℕ → ℝ} {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    (hd : d N = (N : ℝ) + c) (he : e N = (N : ℝ) + B)
    (step : ∀ i, n ≤ i → i < N →
      BellmanMax p (i+1 : ℝ) g (d (i+1)) (d i) ∧
      BellmanMax p (i+1 : ℝ) g (e (i+1)) (e i)) :
    0 ≤ e n - d n ∧ e n - d n ≤ (B-c) * ((n : ℝ)+1) / ((N : ℝ)+1) := by
  have aux : ∀ i, i ≤ N → n ≤ i →
      d i ≤ e i ∧ (e i-d i) * ((N : ℝ)+1) ≤ (B-c) * ((i : ℝ)+1) := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self =>
      intro _
      rw [hd, he, add_sub_add_left_eq_sub]
      exact ⟨by linarith, le_rfl⟩
    | of_succ i hi ih =>
      intro hni
      obtain ⟨hl,hu⟩ := step i hni hi
      obtain ⟨hle,hbound⟩ := ih (Nat.le_succ_of_le hni)
      have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i from hn.trans hni)
      obtain ⟨hv,hgap⟩ := bellman_gap hp (by linarith : (1:ℝ) < i+1) hle hl hu
      refine ⟨hv, ?_⟩
      rw [Nat.cast_succ] at hbound
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < i+1+1)
      have hm := mul_le_mul_of_nonneg_right hgap (by positivity : (0:ℝ) ≤ N+1)
      have hm' := mul_le_mul_of_nonneg_right hbound (by positivity : (0:ℝ) ≤ i+1)
      linarith only [hm,hm']
  obtain ⟨hl,hu⟩ := aux n hN le_rfl
  exact ⟨sub_nonneg.mpr hl, (le_div_iff₀ (by positivity : (0:ℝ) < N+1)).mpr hu⟩

def barrierB (p : ℝ) := p/(1-(2:ℝ)^(-p))-2

theorem barrierB_bounds {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    0 ≤ barrierB p ∧ barrierB p ≤ p ∧
    (1-1/2:ℝ)^p * (1+barrierB p*(1/2)) = 1-(p-barrierB p)*(1/2) := by
  have he : (2:ℝ)^(-p) = (1-1/2:ℝ)^p := by rw [Real.rpow_neg_eq_inv_rpow]; norm_num
  have hu := Real.rpow_le_rpow_of_exponent_ge (x := (1-1/2:ℝ)) (by norm_num) (by norm_num) hp.le
  rw [Real.rpow_one] at hu
  have hl := one_add_mul_self_le_rpow_one_add (s := (-1/2 : ℝ)) (by norm_num) hp.le
  rw [show (1:ℝ) + -1/2 = 1-1/2 by ring] at hl
  have hx : 0 < 1-(1-1/2:ℝ)^p := by linarith
  have h : (barrierB p + 2) * (1-(1-1/2:ℝ)^p) = p := by
    unfold barrierB
    rw [he, sub_add_cancel, div_mul_cancel₀ _ hx.ne']
  refine ⟨?_, ?_, by linarith⟩
  · apply nonneg_of_mul_nonneg_left _ hx
    linarith
  · apply le_of_mul_le_mul_right _ hx
    nlinarith

theorem barrier_discount {p B : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hb : 0 ≤ B) (hb' : B ≤ p)
    (he : (1-1/2:ℝ)^p * (1+B*(1/2)) = 1-(p-B)*(1/2))
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2) :
    (1-z)^p * (1+B*z) ≤ 1-(p-B)*z := by
  let f (x : ℝ) := p * Real.log (1-x) + Real.log (1+B*x) - Real.log (1-(p-B)*x)
  let q (x : ℝ) := p-2*B-1+B*(p-B)*x
  let d (x : ℝ) := p*x*q x / ((1-x)*(1+B*x)*(1-(p-B)*x))
  have pos (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) (1/2)) :
      0 < 1-x ∧ 0 < 1+B*x ∧ 0 < 1-(p-B)*x := by
    exact ⟨by linarith [h.2], by nlinarith [h.1], by nlinarith [h.1,h.2]⟩
  have der (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) (1/2)) : HasDerivAt f (d x) x := by
    obtain ⟨h1,h2,h3⟩ := pos x h
    have a := hasDerivAt_id' x
    convert! (((((a.const_sub 1).log h1.ne').const_mul p).add
      (((a.const_mul B).const_add 1).log h2.ne')).sub
      (((a.const_mul (p-B)).const_sub 1).log h3.ne')) using 1
    dsimp [d,q]
    rw [div_eq_iff (mul_pos (mul_pos h1 h2) h3).ne']
    have hf (a b c : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hc : 0 < c) :
        (p * (-1 / a) + B * 1 / b - -((p - B) * 1) / c) * (a * b * c)
        = -p * b * c + B * a * c + (p - B) * a * b := by
      field_simp
      ring
    rw [hf _ _ _ h1 h2 h3]
    ring
  have repr (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) (1/2)) :
      f x = Real.log ((1-x)^p * (1+B*x)) - Real.log (1-(p-B)*x) := by
    obtain ⟨h1,h2,_⟩ := pos x h
    rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' h2.ne', Real.log_rpow h1]
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f (1/2) = 0 := by rw [repr _ (by constructor <;> norm_num), he, sub_self]
  suffices h : f z ≤ 0 by
    rw [repr _ ⟨hz,hz'⟩] at h
    obtain ⟨h1,h2,h3⟩ := pos z ⟨hz,hz'⟩
    exact (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos h1 _) h2) h3).mp (sub_nonpos.mp h)
  rcases hz.eq_or_lt with h|h
  · rw [← h,f0]
  rcases hz'.eq_or_lt with h'|h'
  · rw [h',f1]
  have mvt (a b : ℝ) (ha : 0 ≤ a) (hb1 : b ≤ 1/2) (hab : a < b) :
      ∃ x ∈ Set.Ioo a b, d x = (f b - f a)/(b-a) :=
    exists_hasDerivAt_eq_slope f d hab
      (fun x hx => (der x ⟨ha.trans hx.1,hx.2.trans hb1⟩).continuousAt.continuousWithinAt)
      (fun x hx => der x ⟨ha.trans hx.1.le,hx.2.le.trans hb1⟩)
  obtain ⟨u,hu,hdu⟩ := mvt 0 z le_rfl hz' h
  obtain ⟨v,hv,hdv⟩ := mvt z (1/2) hz le_rfl h'
  by_contra! bad
  have hp0 : 0 < p := by linarith
  have posd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) (1/2)) :
      0 < (1-x)*(1+B*x)*(1-(p-B)*x) := by
    obtain ⟨h1,h2,h3⟩ := pos x ⟨hx.1.le,hx.2.le⟩
    exact mul_pos (mul_pos h1 h2) h3
  have pu : 0 < d u := by rw [hdu,f0]; exact div_pos (by linarith) (by linarith)
  have pv : d v < 0 := by rw [hdv,f1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have qu : 0 < q u := by
    have H := (div_pos_iff_of_pos_right (posd u ⟨hu.1,hu.2.trans h'⟩)).mp pu
    exact pos_of_mul_pos_right H (mul_pos hp0 hu.1).le
  have qv : 0 < q v := by
    dsimp [q] at qu ⊢
    linarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hb')) (sub_nonneg.mpr (hu.2.trans hv.1).le)]
  exact (div_pos (mul_pos (mul_pos hp0 (h.trans hv.1)) qv)
    (posd v ⟨h.trans hv.1,hv.2⟩)).not_ge pv.le

theorem upper_barrier {p k t g : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hk : 2 ≤ k) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hg : g ≤ p*t-1) :
    g + (k+barrierB p)*(1-t/k)^p ≤ k-1+barrierB p := by
  obtain ⟨hb,hb',he⟩ := barrierB_bounds hp hp2
  have hk0 : 0 < k := by linarith
  have hz : 0 ≤ t/k := div_nonneg ht hk0.le
  have hz' : t/k ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
  have a := mul_le_mul_of_nonneg_left (barrier_discount hp hp2 hb hb' he hz hz') hk0.le
  have h1 : (1-t/k)^p ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have h2 := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr ht1)) (sub_nonneg.mpr h1)
  have h4 : k * (1+barrierB p*(t/k)) = k+barrierB p*t := by field_simp
  have h5 : k * (1-(p-barrierB p)*(t/k)) = k-(p-barrierB p)*t := by field_simp
  rw [mul_left_comm, h4, h5] at a
  linarith

theorem affine_majorant {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t) ≤ p*t-1) :
    Majorant p (fun i => (i:ℝ)+1+barrierB p) := by
  constructor
  · intro i
    exact add_nonneg (by positivity) (barrierB_bounds hp hp2).1
  · intro i t ht
    have a := upper_barrier hp hp2 (k := (i:ℝ)+2)
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) ht.1 ht.2 (hg t ht)
    simp only [Nat.cast_succ]
    linarith

theorem affine_estimate {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t) ≤ p*t-1)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    Summable (fun i => |T y i| ^ p) ∧
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) +
      Acoeff p * (1+barrierB p) - M p ^ p := by
  simpa only [Nat.cast_zero, zero_add] using majorant_bound hp (affine_majorant hp hp2 hg) hy h

theorem ratio_admissible {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (n : ℕ) :
    (n+1 : ℝ)*ratio y n/(n+2-ratio y n) ≤ ratio y (n+1) := by
  have hn : ratio y n < (n+2 : ℝ) := by linarith [(ratio_range hy h n).2, Nat.cast_nonneg (α := ℝ) n]
  rw [show (n+1:ℝ) = n+2-1 by ring]
  apply (admissible (s := C y n) (mean_bounds hy h n).1 (by positivity) hn).mp
  rw [← ratio_step y n _ (ratio_formula hy h n), ← ratio_formula hy h (n+1), ← ratio_formula hy h n]
  exact hy.2.1 (Nat.le_succ _)

/-- Since log x ≤ x−1, the two weighted logarithms sum to at most zero. -/
theorem hp_bound {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : Acoeff p ≤ M p ^ p := by
  have h0 : 0 < p := by linarith
  have hr : 0 < p - 1 := by linarith
  have hm : 0 < M p := div_pos zero_lt_one hr
  apply (Real.log_le_log_iff (coeff_pos hp) (Real.rpow_pos_of_pos hm p)).mp
  unfold Acoeff M
  unfold M at hm
  rw [Real.log_div (Real.rpow_pos_of_pos h0 _).ne' hr.ne', Real.log_rpow h0,
    Real.log_rpow hm, Real.log_div one_ne_zero hr.ne', Real.log_one]
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hr.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h0)
    (show 0 ≤ 2-p by linarith)
  linarith

def barrierC (p : ℝ) := (p-1)/(2*p)

theorem barrierC_bounds {p : ℝ} (hp : 1 < p) :
    0 < barrierC p ∧ barrierC p < 1 ∧ 2*barrierC p-1 = -1/p := by
  have hp0 : 0 < p := by linarith
  unfold barrierC
  refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem lower_discount {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    1-(1-barrierC p)*x ≤ (1+barrierC p*x)*(1-x/p)^p := by
  let c := barrierC p
  have hp0 : 0 < p := by linarith
  obtain ⟨hc,hc1,hc2⟩ : 0 < c ∧ c < 1 ∧ 2*c-1 = -1/p := barrierC_bounds hp
  let f (y : ℝ) := Real.log (1+c*y) + p * Real.log (1-y/p) - Real.log (1-(1-c)*y)
  let d (y : ℝ) := c*(1-c)*y^2 / ((1+c*y)*(1-y/p)*(1-(1-c)*y))
  have pos (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) x) :
      0 < 1+c*y ∧ 0 < 1-y/p ∧ 0 < 1-(1-c)*y := by
    refine ⟨by nlinarith [h.1], sub_pos.mpr ((div_lt_one hp0).mpr (by linarith [h.2])), ?_⟩
    nlinarith [h.1,h.2]
  have der (y : ℝ) (h : y ∈ Set.Icc (0:ℝ) x) : HasDerivAt f (d y) y := by
    obtain ⟨h1,h2,h3⟩ := pos y h
    have a := hasDerivAt_id' y
    convert! (((((a.const_mul c).const_add 1).log h1.ne').add
      ((((a.div_const p).const_sub 1).log h2.ne').const_mul p)).sub
      (((a.const_mul (1-c)).const_sub 1).log h3.ne')) using 1
    dsimp [d]
    rw [div_eq_iff (mul_pos (mul_pos h1 h2) h3).ne']
    have hf (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
        (c * 1 / a + p * (-(1/p) / b) - -((1-c)*1) / w) * (a*b*w)
        = c*b*w - a*w + (1-c)*a*b := by
      field_simp
      ring
    rw [hf _ _ _ h1 h2 h3]
    have eq : y/p = -(2*c-1)*y := by rw [hc2]; ring
    rw [eq]
    ring
  have fn : 0 ≤ f x := by
    have f0 : f 0 = 0 := by simp [f]
    rcases hx.eq_or_lt with h|h
    · rw [← h, f0]
    obtain ⟨u,hu,hdu⟩ := exists_hasDerivAt_eq_slope f d h
      (fun y hy => (der y hy).continuousAt.continuousWithinAt)
      (fun y hy => der y ⟨hy.1.le,hy.2.le⟩)
    obtain ⟨h1,h2,h3⟩ := pos u ⟨hu.1.le,hu.2.le⟩
    have hd : 0 ≤ d u := div_nonneg
      (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hc1.le)) (sq_nonneg u))
      (mul_pos (mul_pos h1 h2) h3).le
    rw [hdu,f0,sub_zero,sub_zero] at hd
    simpa using (le_div_iff₀ h).mp hd
  obtain ⟨h1,h2,h3⟩ := pos x ⟨hx,le_rfl⟩
  apply (Real.log_le_log_iff h3 (mul_pos h1 (Real.rpow_pos_of_pos h2 _))).mp
  rw [Real.log_mul h1.ne' (Real.rpow_pos_of_pos h2 _).ne', Real.log_rpow h2]
  exact sub_nonneg.mp fn

theorem lower_barrier {p k : ℝ} (hp : 1 < p) (hk : 2 ≤ k) :
    k-1+barrierC p ≤ (k+barrierC p)*(1-1/(p*k))^p := by
  have hk0 : 0 < k := by linarith
  have hp0 : 0 < p := by linarith
  have a := mul_le_mul_of_nonneg_left
    (lower_discount hp (by positivity : (0:ℝ) ≤ 1/k)
      ((div_le_iff₀ hk0).mpr (by linarith))) hk0.le
  rw [← mul_assoc, show k*(1-(1-barrierC p)*(1/k)) = k-1+barrierC p by field_simp; ring,
    show k*(1+barrierC p*(1/k)) = k+barrierC p by field_simp,
    show 1/k/p = 1/(p*k) by field_simp] at a
  exact a


theorem bellman_point_deficit {f a : ℕ → ℝ} {s : ℝ} (hf : HasSum f s)
    (ha : ∀ n, 0 ≤ a n) (h : ∀ n, f n + a (n+1) ≤ a n) (m : ℕ) :
    a m - a (m+1) - f m ≤ a 0 - s := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((tendsto_const_nhds (x := a 0)).sub hf.tendsto_sum_nat)
  filter_upwards [eventually_gt_atTop m] with N hN
  calc
    _ ≤ ∑ i ∈ range N, (a i - a (i+1) - f i) :=
      single_le_sum (f := fun i => a i - a (i+1) - f i)
        (fun i _ => by linarith [h i]) (mem_range.mpr hN)
    _ ≤ a 0 - ∑ i ∈ range N, f i := by
      rw [sum_sub_distrib, sum_range_sub' a]
      linarith [ha N]

theorem majorant_rigidity {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} (hb : Majorant p b)
    (hc : b 0 = M p ^ p / Acoeff p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1)
    (he : (∑' i, |T y i| ^ p) = M p ^ p * (∑' i, |y i| ^ p)) (i : ℕ) :
    Phi p (p*ratio y i) + b (i+1) * (1-ratio y i/(i+2 : ℝ)) ^ p = b i := by
  have hf := fundamental hp hy h (majorant_bound hp hb hy h).1
  rw [he, sub_self, zero_div, zero_add, ← hc] at hf
  have gap := bellman_point_deficit (a := fun n => b n * C y n ^ p) hf
    (fun n => mul_nonneg (hb.1 n) (Real.rpow_nonneg (mean_bounds hy h n).1.le _))
    (majorant_step hb hy h) i
  have hs := (mean_bounds hy h i).1
  have ht := ratio_range hy h i
  have hn : 0 ≤ 1-ratio y i/(i+2 : ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity : (0:ℝ) < i+2)).mpr (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) i])
  change b i * C y i ^ p - b (i+1) * C y (i+1) ^ p -
    C y i ^ p * Phi p (p*ratio y i) ≤ b 0 * C y 0 ^ p - b 0 at gap
  rw [show C y 0 = 1 by simp [C,h], Real.one_rpow, mul_one, sub_self,
      ratio_step y i _ (ratio_formula hy h i), Real.mul_rpow hs.le hn] at gap
  apply le_antisymm (hb.2 i _ ht)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hs p)
  linarith only [gap]

theorem majorant_strict_step {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} (hb : Majorant p b)
    (hc : b 0 = M p ^ p / Acoeff p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1)
    (i : ℕ) (hi : Phi p (p*ratio y i) + b (i+1) * (1-ratio y i/(i+2 : ℝ)) ^ p < b i) :
    (∑' j, |T y j| ^ p) < M p ^ p * (∑' j, |y j| ^ p) := by
  apply lt_of_le_of_ne
  · linarith [(majorant_bound hp hb hy h).2, (eq_div_iff (coeff_pos hp).ne').mp hc]
  · exact fun he => hi.ne (majorant_rigidity hp hb hc hy h he i)


def auxRatio (p x : ℝ) := ((p-1)*x^p-p^2*(x-1))/(p-x)^p

theorem aux_deriv {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hu : x < p) :
    HasDerivAt (auxRatio p) (p^2*(p-1)*(x^(p-1)-x) / ((p-x)^p*(p-x))) x := by
  have h := sub_pos.mpr hu
  have a := hasDerivAt_id' x
  have b := a.rpow_const (p := p) (Or.inr hp.le)
  have c := (a.const_sub p).rpow_const (p := p) (Or.inr hp.le)
  convert! (((b.const_mul (p-1)).sub ((a.sub_const 1).const_mul (p^2))).div c
    (Real.rpow_pos_of_pos h p).ne') using 1
  simp only [Pi.sub_apply]
  rw [Real.rpow_sub_one h.ne', show x^p = x^(p-1)*x by
    rw [← Real.rpow_add_one' hx (by linarith : p-1+1 ≠ 0), sub_add_cancel]]
  have hh := Real.rpow_pos_of_pos h p
  field_simp
  ring

theorem aux_max {p u : ℝ} (hp : 1 < p) (hp2 : p < 2) (hu : 0 ≤ u) (hl : u < p) :
    auxRatio p u ≤ auxRatio p 1 := by
  let d (x : ℝ) := p^2*(p-1)*(x^(p-1)-x) / ((p-x)^p*(p-x))
  have mvt (a b : ℝ) (ha : 0 ≤ a) (hb : b < p) (hab : a < b) :
      ∃ x ∈ Set.Ioo a b, d x = (auxRatio p b - auxRatio p a)/(b-a) :=
    exists_hasDerivAt_eq_slope (auxRatio p) d hab
      (fun x hx => (aux_deriv hp (ha.trans hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt)
      (fun x hx => aux_deriv hp (ha.trans hx.1.le) (hx.2.trans hb))
  rcases lt_trichotomy u 1 with h|h|h
  · obtain ⟨x,hx,e⟩ := mvt u 1 hu hp h
    have a := Real.rpow_le_rpow_of_exponent_ge (hu.trans_lt hx.1) hx.2.le (by linarith : p-1 ≤ 1)
    rw [Real.rpow_one] at a
    have b : 0 ≤ d x := by
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sub_nonneg.mpr a))
        (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (by linarith [hx.2]))
    rw [e, le_div_iff₀ (sub_pos.mpr h), zero_mul] at b
    exact sub_nonneg.mp b
  · rw [h]
  · obtain ⟨x,hx,e⟩ := mvt 1 u zero_le_one hl h
    have a := Real.rpow_le_rpow_of_exponent_le hx.1.le (by linarith : p-1 ≤ 1)
    rw [Real.rpow_one] at a
    have b : d x ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg _) (by linarith)) (sub_nonpos.mpr a))
        (mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _) (by linarith [hx.2]))
    rw [e, div_le_iff₀ (sub_pos.mpr h), zero_mul] at b
    exact sub_nonpos.mp b

theorem tangent_phi {p u : ℝ} (hp : 1 < p) (hp2 : p < 2) (hu : 0 ≤ u) (hl : u ≤ p) :
    Phi p u ≤ u-1 := by
  have hp0 : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  have hrp := Real.rpow_pos_of_pos hr p
  unfold Phi
  rw [Real.div_rpow (sub_nonneg.mpr hl) hr.le]
  rcases hl.eq_or_lt with h|h
  · subst u
    rw [sub_self, Real.zero_rpow hp0.ne', zero_div, sub_zero]
    have a := Real.rpow_le_rpow_of_exponent_le hp.le hp2.le
    rw [Real.rpow_two] at a
    field_simp
    nlinarith
  · have a := aux_max hp hp2 hu h
    unfold auxRatio at a
    rw [Real.one_rpow, mul_one, sub_self, mul_zero, sub_zero,
      div_le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr h) p) hrp] at a
    field_simp
    linarith

theorem tangent_g {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t) ≤ p*t-1 := by
  intro t ht
  exact tangent_phi hp hp2 (mul_nonneg (by linarith) ht.1)
    (mul_le_of_le_one_right (by linarith) ht.2)

theorem boundary_normalized {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    Summable (fun i => |T y i| ^ p) ∧
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) +
      Acoeff p * (1+barrierB p) - M p ^ p :=
  affine_estimate hp hp2 (tangent_g hp hp2) hy h

theorem fundamental_normalized {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    HasSum (fun n => C y n ^ p * Phi p (U p y n))
      (((∑' n, |T y n| ^ p) - M p ^ p * ∑' n, |y n| ^ p) / Acoeff p +
        M p ^ p / Acoeff p) :=
  fundamental hp hy h (boundary_normalized hp hp2 hy h).1

theorem strict_normalized {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    M p ^ p * (∑' n, |y n| ^ p) < (∑' n, |T y n| ^ p) ↔
    M p ^ p / Acoeff p < ∑' n, C y n ^ p * Phi p (U p y n) :=
  strict_criterion hp hy h (boundary_normalized hp hp2 hy h).1

theorem functional_upper {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    (∑' n, C y n ^ p * Phi p (U p y n)) ≤ 1 + barrierB p := by
  rw [(fundamental_normalized hp hp2 hy h).tsum_eq, ← add_div, div_le_iff₀ (coeff_pos hp)]
  linarith [(boundary_normalized hp hp2 hy h).2]

def objective (p : ℝ) (y : ℕ → ℝ) := ∑' n, C y n ^ p * Phi p (U p y n)
def values (p : ℝ) : Set ℝ := {v | ∃ y, Cone p y ∧ y 0 = 1 ∧ objective p y = v}
def V (p : ℝ) := sSup (values p)

theorem values_nonempty {p : ℝ} (hp : 1 < p) : (values p).Nonempty :=
  ⟨_, spike, spike_cone (by linarith), by simp [spike], rfl⟩

theorem values_bdd {p : ℝ} (hp : 1 < p) (hq : p < 2) : BddAbove (values p) := by
  refine ⟨1 + barrierB p, ?_⟩
  rintro _ ⟨y,hy,h,rfl⟩
  exact functional_upper hp hq hy h

theorem objective_le_V {p : ℝ} (hp : 1 < p) (hq : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) : objective p y ≤ V p :=
  le_csSup (values_bdd hp hq) ⟨y,hy,h,rfl⟩

theorem V_majorant {p : ℝ} (hp : 1 < p) {b : ℕ → ℝ} (hb : Majorant p b) :
    V p ≤ b 0 := by
  apply csSup_le (values_nonempty hp)
  rintro _ ⟨y,hy,h,rfl⟩
  obtain ⟨ht,hu⟩ := majorant_bound hp hb hy h
  unfold objective
  rw [(fundamental hp hy h ht).tsum_eq, ← add_div, div_le_iff₀ (coeff_pos hp)]
  linarith

theorem V_upper {p : ℝ} (hp : 1 < p) (hq : p < 2) : V p ≤ 1 + barrierB p := by
  simpa using V_majorant hp (affine_majorant hp hq (tangent_g hp hq))

theorem V_criterion {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    M p ^ p / Acoeff p < V p ↔ ∃ y, Cone p y ∧ y 0 = 1 ∧
      M p ^ p * (∑' n, |y n| ^ p) < (∑' n, |T y n| ^ p) := by
  constructor
  · intro he
    obtain ⟨v,⟨y,hy,h,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (values_nonempty hp) he
    exact ⟨y,hy,h,(strict_normalized hp hq hy h).mpr hv⟩
  · rintro ⟨y,hy,h,he⟩
    exact lt_of_lt_of_le ((strict_normalized hp hq hy h).mp he) (objective_le_V hp hq hy h)

theorem V_deficit {p : ℝ} (hp : 1 < p) (hq : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    (∑' n, |T y n| ^ p) ≤ M p ^ p * (∑' n, |y n| ^ p) + Acoeff p * V p - M p ^ p := by
  have a := objective_le_V hp hq hy h
  unfold objective at a
  rw [(fundamental_normalized hp hq hy h).tsum_eq, ← add_div, div_le_iff₀ (coeff_pos hp)] at a
  linarith

/-- Controls are indexed from zero, so the denominator at step i is i+2. -/
def Controls (t : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧
  ∀ i : ℕ, (i+1 : ℝ) * t i / (i+2-t i : ℝ) ≤ t (i+1)

def controlMean (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => controlMean t n * (1 - t n / (n+2 : ℝ))

def reconstruct (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => controlMean t n * (1 - t n)

theorem reconstruct_mean (t : ℕ → ℝ) (n : ℕ) :
    C (reconstruct t) n = controlMean t n := by
  induction n with
  | zero => simp [C, reconstruct, controlMean]
  | succ n ih =>
    have e : reconstruct t (n+1) = C (reconstruct t) n * (1-t n) := by
      rw [ih, reconstruct]
    rw [ratio_step _ _ _ e, ih, controlMean]

theorem controlMean_pos {t : ℕ → ℝ} (ht : Controls t) (n : ℕ) : 0 < controlMean t n := by
  induction n with
  | zero => simp [controlMean]
  | succ n ih =>
    rw [controlMean]
    exact mul_pos ih (sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < n+2)).mpr
      ((ht.1 n).2.trans_lt (by linarith [Nat.cast_nonneg (α := ℝ) n]))))

theorem reconstruct_ratio {t : ℕ → ℝ} (ht : Controls t) (n : ℕ) :
    ratio (reconstruct t) n = t n := by
  unfold ratio
  rw [reconstruct_mean, reconstruct, mul_div_cancel_left₀ _ (controlMean_pos ht n).ne',
    sub_sub_cancel]

theorem reconstruct_order {t : ℕ → ℝ} (ht : Controls t) :
    reconstruct t 0 = 1 ∧ (∀ n, 0 ≤ reconstruct t n) ∧ Antitone (reconstruct t) := by
  refine ⟨by rw [reconstruct], ?_, antitone_nat_of_succ_le ?_⟩
  · rintro (_|n)
    · simp [reconstruct]
    · rw [reconstruct]
      exact mul_nonneg (controlMean_pos ht n).le (sub_nonneg.mpr (ht.1 n).2)
  · rintro (_|n)
    · simpa [reconstruct, controlMean] using (ht.1 0).1
    · rw [reconstruct, reconstruct, controlMean]
      have hk : t n < (n+2 : ℝ) :=
        (ht.1 n).2.trans_lt (by linarith [Nat.cast_nonneg (α := ℝ) n])
      apply (admissible (controlMean_pos ht n) (by positivity) hk).mpr
      rw [show (n+2 : ℝ)-1 = n+1 by ring]
      exact ht.2 n

theorem reconstruct_unique {t y : ℕ → ℝ} (h : y 0 = 1)
    (hy : ∀ n, y (n+1) = C y n * (1-t n)) : y = reconstruct t := by
  have hc (n : ℕ) : C y n = controlMean t n := by
    induction n with
    | zero => simp [C, h, controlMean]
    | succ n ih => rw [ratio_step _ _ _ (hy n), ih, controlMean]
  funext n
  cases n with
  | zero => rw [h, reconstruct]
  | succ n => rw [hy n, hc, reconstruct]

theorem reconstruct_finite {t : ℕ → ℝ} {N : ℕ} (h : ∀ i ≥ N, t i = 1) :
    ∀ i ≥ N+1, reconstruct t i = 0 := by
  rintro (_|i) hi
  · exact False.elim (Nat.not_succ_le_zero N hi)
  · rw [reconstruct, h i (Nat.le_of_succ_le_succ hi), sub_self, mul_zero]

theorem reconstruct_cone {p : ℝ} (hp : 0 < p) {t : ℕ → ℝ} (ht : Controls t)
    {N : ℕ} (h : ∀ i ≥ N, t i = 1) : Cone p (reconstruct t) := by
  refine ⟨(reconstruct_order ht).2.1, (reconstruct_order ht).2.2, ?_⟩
  apply summable_of_ne_finset_zero (s := range (N+1))
  intro i hi
  rw [reconstruct_finite h i (le_of_not_gt fun hl => hi (mem_range.mpr hl)),
    abs_zero, Real.zero_rpow hp.ne']


def scaledControls (t : ℕ → ℝ) (a : ℝ) (N i : ℕ) : ℝ :=
  if i < N then a*t i else 1

theorem scaled_admissible {t : ℕ → ℝ} (ht : Controls t) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1) (N : ℕ) : Controls (scaledControls t a N) := by
  have le (n : ℕ) : a*t n ≤ t n := mul_le_of_le_one_left (ht.1 n).1 ha'
  have he (n : ℕ) : a*t n ≤ scaledControls t a N n := by
    unfold scaledControls
    split
    · exact le_rfl
    · exact (le n).trans (ht.1 n).2
  constructor
  · intro n
    refine ⟨(mul_nonneg ha (ht.1 n).1).trans (he n), ?_⟩
    unfold scaledControls
    split
    · exact (le n).trans (ht.1 n).2
    · exact le_rfl
  · intro n
    by_cases h : n < N
    · rw [show scaledControls t a N n = a*t n from if_pos h]
      have hpos : 0 < (n+2 : ℝ)-t n := by linarith [Nat.cast_nonneg (α := ℝ) n, (ht.1 n).2]
      calc
        _ ≤ (n+1 : ℝ) * (a*t n) / (n+2-t n : ℝ) := by
          exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg ha (ht.1 n).1))
            hpos (sub_le_sub_left (le n) _)
        _ = a * ((n+1 : ℝ)*t n / (n+2-t n : ℝ)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ht.2 n) ha).trans (he _)
    · have h' : ¬ n+1 < N := fun l => h (Nat.lt_of_succ_lt l)
      simp only [scaledControls, if_neg h, if_neg h', mul_one]
      rw [show (n+2 : ℝ)-1 = n+1 by ring, div_self (by positivity : (n+1 : ℝ) ≠ 0)]

theorem transported_witness {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (N : ℕ) :
    ∃ z, Cone q z ∧ z 0 = 1 ∧ (∀ i < N, U q z i = U p y i) ∧
      (∀ i ≥ N, U q z i = q) ∧ (∀ i ≥ N+1, z i = 0) := by
  have hq := hp.trans_le hpq
  have hctrl : Controls (ratio y) := ⟨ratio_range hy h, ratio_admissible hy h⟩
  let t := scaledControls (ratio y) (p/q) N
  have ht : Controls t := scaled_admissible hctrl (div_nonneg hp.le hq.le) ((div_le_one hq).mpr hpq) N
  have hl (i : ℕ) (hi : i ≥ N) : t i = 1 := if_neg (not_lt.mpr hi)
  refine ⟨reconstruct t, reconstruct_cone hq ht hl, (reconstruct_order ht).1, ?_, ?_,
    reconstruct_finite hl⟩
  · intro i hi
    change q * ratio (reconstruct t) i = p * ratio y i
    rw [reconstruct_ratio ht, show t i = p/q*ratio y i from if_pos hi, ← mul_assoc,
      mul_div_cancel₀ _ hq.ne']
  · intro i hi
    change q * ratio (reconstruct t) i = q
    rw [reconstruct_ratio ht, hl i hi, mul_one]


theorem power_scale {p c : ℝ} {z : ℕ → ℝ} (hc : 0 ≤ c)
    (hz : Summable (fun i => |z i| ^ p)) :
    HasSum (fun i => |c * z i| ^ p) (c ^ p * ∑' i, |z i| ^ p) := by
  simpa only [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
    using hz.hasSum.mul_left (c ^ p)

theorem cone_scale {p c : ℝ} {z : ℕ → ℝ} (hc : 0 ≤ c) (hz : Cone p z) :
    Cone p (fun i => c * z i) :=
  ⟨fun i => mul_nonneg hc (hz.1 i), fun _ _ hij => mul_le_mul_of_nonneg_left
    (hz.2.1 hij) hc, (power_scale hc hz.2.2).summable⟩

theorem cone_normalize {p : ℝ} (hp : 0 < p) {y : ℕ → ℝ} (hy : Cone p y) :
    ∃ z, Cone p z ∧ z 0 = 1 ∧ y = (fun i => y 0 * z i) := by
  rcases (hy.1 0).eq_or_lt with h|h
  · refine ⟨spike, spike_cone hp, by simp [spike], ?_⟩
    funext i
    rw [← h, zero_mul]
    exact le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h.ge) (hy.1 i)
  · refine ⟨_, cone_scale ((inv_pos.mpr h).le) hy, inv_mul_cancel₀ h.ne', ?_⟩
    funext i
    exact (mul_inv_cancel_left₀ h.ne' (y i)).symm

theorem T_scale (c : ℝ) (z : ℕ → ℝ) (i : ℕ) :
    T (fun j => c * z j) i = c * T z i := by
  unfold T C
  rw [← mul_sum]
  ring

theorem boundary_full {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) :
    Summable (fun i => |T y i| ^ p) ∧
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) +
      (Acoeff p * (1+barrierB p) - M p ^ p) * (y 0) ^ p := by
  obtain ⟨z,hz,h1,he⟩ := cone_normalize (by linarith : 0 < p) hy
  obtain ⟨ht,hb⟩ := boundary_normalized hp hp2 hz h1
  have a := power_scale (hy.1 0) hz.2.2
  have b := power_scale (hy.1 0) ht
  have e (i : ℕ) : T y i = y 0 * T z i := by
    exact (congrArg (fun x => T x i) he).trans (T_scale _ _ _)
  have f (i : ℕ) : y i = y 0 * z i := congrFun he i
  simp_rw [← e] at b
  simp_rw [← f] at a
  refine ⟨b.summable, ?_⟩
  rw [a.tsum_eq, b.tsum_eq]
  linarith only [mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (hy.1 0) p)]

theorem escape_excluded {p A : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (ha : M p ^ p < A) {y : ℕ → ℕ → ℝ} (hy : ∀ j, Cone p (y j))
    (hn : ∀ j, (∑' i, |y j i| ^ p) = 1)
    (ht : Tendsto (fun j => ∑' i, |T (y j) i| ^ p) atTop (𝓝 A)) :
    ¬ Tendsto (fun j => y j 0) atTop (𝓝 0) := by
  intro h0
  have hpos : 0 < p := by linarith
  have h := (Real.continuous_rpow_const hpos.le).continuousAt.tendsto.comp h0
  simp only [Function.comp_def, Real.zero_rpow hpos.ne'] at h
  have hh := (tendsto_const_nhds (x := M p ^ p)).add
    (h.const_mul (Acoeff p * (1+barrierB p) - M p ^ p))
  rw [mul_zero, add_zero] at hh
  apply ha.not_ge
  apply le_of_tendsto_of_tendsto ht hh
  apply Eventually.of_forall
  intro j
  simpa only [hn j, mul_one] using (boundary_full hp hp2 (hy j)).2


theorem maximizing_limit_nonzero {p A : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (ha : M p ^ p < A) {y : ℕ → ℕ → ℝ} (hy : ∀ j, Cone p (y j))
    (hn : ∀ j, (∑' i, |y j i| ^ p) = 1)
    (ht : Tendsto (fun j => ∑' i, |T (y j) i| ^ p) atTop (𝓝 A))
    {z : ℕ → ℝ} (hz : ∀ i, Tendsto (fun j => y j i) atTop (𝓝 (z i))) :
    0 < z 0 ∧ z ≠ 0 := by
  have hne : z 0 ≠ 0 := by
    intro h
    exact escape_excluded hp hp2 ha hy hn ht (h ▸ hz 0)
  refine ⟨lt_of_le_of_ne (ge_of_tendsto (hz 0) (Eventually.of_forall (fun j => (hy j).1 0)))
    hne.symm, fun h => hne ?_⟩
  rw [h]
  rfl

theorem maximizing_mass_gap {p A : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (ha : M p ^ p < A) {y : ℕ → ℕ → ℝ} (hy : ∀ j, Cone p (y j))
    (hn : ∀ j, (∑' i, |y j i| ^ p) = 1)
    (ht : Tendsto (fun j => ∑' i, |T (y j) i| ^ p) atTop (𝓝 A)) :
    ∀ᶠ j in atTop, (A - M p ^ p)/2 <
      (Acoeff p * (1+barrierB p) - M p ^ p) * (y j 0) ^ p := by
  filter_upwards [ht.eventually (lt_mem_nhds (show (A + M p ^ p)/2 < A by linarith))]
    with j hj
  have h := (boundary_full hp hp2 (hy j)).2
  rw [hn j, mul_one] at h
  change (A + M p ^ p)/2 < ∑' i, |T (y j) i| ^ p at hj
  linarith only [h,hj]

-- The least majorant above the lower barrier is a genuine Bellman fixed point.
theorem barrier_test {p : ℝ} (hp : 1 < p) (i : ℕ) :
    (i:ℝ)+1+barrierC p ≤ Phi p (p*(1/p)) +
      ((↑(i+1 : ℕ):ℝ)+1+barrierC p) * (1-(1/p)/(i+2 : ℝ))^p := by
  have hp0 : 0 < p := by linarith
  have h1 : p-1 ≠ 0 := by linarith
  have hg : Phi p (p*(1/p)) = 0 := by
    rw [show p*(1/p) = 1 by field_simp]
    simp [Phi, div_self h1]
  rw [hg,zero_add, Nat.cast_succ, div_div]
  have he := lower_barrier hp (k := (i:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) i])
  convert he using 1 <;> ring

theorem barrier_order {p : ℝ} (hp : 1 < p) (hp2 : p < 2) : barrierC p ≤ barrierB p := by
  have hp0 : 0 < p := by linarith
  have ht : 1/p ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hp0).mpr hp.le⟩
  have u := (affine_majorant hp hp2 (tangent_g hp hp2)).2 0 (1/p) ht
  have l := barrier_test hp 0
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.zero_add, zero_add] at u l
  have w : (1-(1/p)/2)^p < 1 := Real.rpow_lt_one (by linarith [ht.2])
    (sub_lt_self _ (by positivity)) hp0
  apply le_of_mul_le_mul_right _ (sub_pos.mpr w)
  linarith

def bellmanCandidates (p : ℝ) (i : ℕ) : Set ℝ :=
  {x | ∃ b : ℕ → ℝ, Majorant p b ∧ (∀ j : ℕ, (j:ℝ)+1+barrierC p ≤ b j) ∧ b i = x}

def bellmanValue (p : ℝ) (i : ℕ) := sInf (bellmanCandidates p i)

theorem bellmanCandidate_upper {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (i : ℕ) :
    (i:ℝ)+1+barrierB p ∈ bellmanCandidates p i :=
  ⟨_, affine_majorant hp hp2 (tangent_g hp hp2), fun _ =>
    add_le_add_right (barrier_order hp hp2) _, rfl⟩

theorem bellmanCandidate_lower (p : ℝ) (i : ℕ) :
    (i:ℝ)+1+barrierC p ∈ lowerBounds (bellmanCandidates p i) := by
  rintro _ ⟨b,_,hl,rfl⟩
  exact hl i

theorem bellmanValue_bounds {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (i : ℕ) :
    (i:ℝ)+1+barrierC p ≤ bellmanValue p i ∧ bellmanValue p i ≤ (i:ℝ)+1+barrierB p := by
  have hu := bellmanCandidate_upper hp hp2 i
  exact ⟨le_csInf ⟨_,hu⟩ (fun _ hx => bellmanCandidate_lower p i hx),
    csInf_le ⟨_,bellmanCandidate_lower p i⟩ hu⟩

theorem bellmanValue_le {p : ℝ} {b : ℕ → ℝ} (hb : Majorant p b)
    (hl : ∀ i : ℕ, (i:ℝ)+1+barrierC p ≤ b i) (i : ℕ) : bellmanValue p i ≤ b i :=
  csInf_le ⟨_,bellmanCandidate_lower p i⟩ ⟨b,hb,hl,rfl⟩

theorem discount_nonneg {p t : ℝ} (i : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ (1-t/(i+2:ℝ))^p := by
  apply Real.rpow_nonneg
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [ht.2, Nat.cast_nonneg (α := ℝ) i]))

theorem bellmanValue_majorant {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    Majorant p (bellmanValue p) := by
  constructor
  · intro i
    exact le_trans (add_nonneg (by positivity) (barrierC_bounds hp).1.le)
      (bellmanValue_bounds hp hp2 i).1
  · intro i t ht
    refine le_csInf ⟨_,bellmanCandidate_upper hp hp2 i⟩ ?_
    rintro _ ⟨b,hb,hl,rfl⟩
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (bellmanValue_le hb hl (i+1)) (discount_nonneg i ht))) (hb.2 i t ht)

theorem bellmanValue_le_of_upper {p v : ℝ} (hp : 1 < p) (hp2 : p < 2) (i : ℕ)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Phi p (p*t) + bellmanValue p (i+1) * (1-t/(i+2:ℝ))^p ≤ v) :
    bellmanValue p i ≤ v := by
  have hu := bellmanValue_majorant hp hp2
  have hl := fun j => (bellmanValue_bounds hp hp2 j).1
  have ht : 1/p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr hp.le⟩
  have hv0 : (i:ℝ)+1+barrierC p ≤ v :=
    (barrier_test hp i).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hl (i+1)) (discount_nonneg i ht))).trans (hv _ ht))
  let b (j : ℕ) := if j = i then min (bellmanValue p i) v else bellmanValue p j
  have hle (j : ℕ) : b j ≤ bellmanValue p j := by
    by_cases hj : j = i
    · simp [b,hj]
    · simp [b,hj]
  have hlo (j : ℕ) : (j:ℝ)+1+barrierC p ≤ b j := by
    by_cases hj : j = i
    · subst j; simpa [b] using le_min (hl i) hv0
    · simpa [b,hj] using hl j
  have hb : Majorant p b := by
    refine ⟨fun j => le_trans (add_nonneg (by positivity) (barrierC_bounds hp).1.le) (hlo j), ?_⟩
    intro j t h
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (hle (j+1)) (discount_nonneg j h))) ?_
    by_cases hj : j = i
    · subst j; simpa [b] using le_min (hu.2 i t h) (hv t h)
    · simpa [b,hj] using hu.2 j t h
  exact (bellmanValue_le hb hlo i).trans (by simp [b])

theorem bellmanValue_attained {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (i : ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, bellmanValue p i =
      Phi p (p*t) + bellmanValue p (i+1) * (1-t/(i+2:ℝ))^p := by
  let f (t : ℝ) := Phi p (p*t) + bellmanValue p (i+1) * (1-t/(i+2:ℝ))^p
  have hc : Continuous f := by
    have hr := Real.continuous_rpow_const (q := p) (by linarith)
    have hpt : Continuous (fun t : ℝ => p*t) := continuous_const.mul continuous_id
    exact (continuous_const.mul ((hr.comp hpt).sub
      (hr.comp ((continuous_const.sub hpt).div_const _)))).add
      (continuous_const.mul (hr.comp (continuous_const.sub (continuous_id.div_const _))))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    hc.continuousOn
  exact ⟨t,ht,le_antisymm (bellmanValue_le_of_upper hp hp2 i (fun x hx => hm hx))
    ((bellmanValue_majorant hp hp2).2 i t ht)⟩


theorem V_bellman {p : ℝ} (hp : 1 < p) (hq : p < 2) : V p ≤ bellmanValue p 0 :=
  V_majorant hp (bellmanValue_majorant hp hq)

theorem U_range {p : ℝ} (hp : 0 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (i : ℕ) :
    U p y i ∈ Set.Icc (0:ℝ) p :=
  ⟨mul_nonneg hp.le (ratio_range hy h i).1, mul_le_of_le_one_right hp.le (ratio_range hy h i).2⟩

theorem mean_U_step {p : ℝ} (hp : 0 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (i : ℕ) :
    C y (i+1) = C y i * (1-(U p y i / (i+2:ℝ))/p) := by
  rw [ratio_step y i _ (ratio_formula hy h i)]
  change _ = C y i * (1-(p*ratio y i / (i+2:ℝ))/p)
  field_simp

theorem V_transport {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq : q < 2)
    (hs : ∀ u ∈ Set.Icc (0:ℝ) p, Phi p u ≤ Phi q u) : V p ≤ V q := by
  have hp0 : 0 < p := by linarith
  have hq1 := hp.trans_le hpq
  apply csSup_le (values_nonempty hp)
  rintro _ ⟨y,hy,h,rfl⟩
  by_contra! hlt
  have hf := (fundamental_normalized hp (hpq.trans_lt hq) hy h).summable.hasSum
  obtain ⟨N,ha⟩ := transport_series hf hlt
  obtain ⟨z,hz,hz0,he,ht,_⟩ := transported_witness hp0 hpq hy h N
  apply (not_lt_of_ge (objective_le_V hq1 hq hz hz0))
  refine ha (fun i => C z i ^ q / C y i ^ p) (fun i => C z i ^ q * Phi q (U q z i)) _ ?_ ?_ ?_ ?_
    (fundamental_normalized hq1 hq hz hz0).summable.hasSum
  · simp [C,h,hz0]
  · intro i hi
    rw [mean_U_step hp0 hy h i, mean_U_step (hp0.trans_le hpq) hz hz0 i, he i (by omega)]
    have hc : U p y i / (i+2:ℝ) < p := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < i+2)).mpr
      nlinarith [(U_range hp0 hy h i).2, Nat.cast_nonneg (α := ℝ) i]
    exact transport_ratio hp0 hpq hc (mean_bounds hy h i).1 (mean_bounds hz hz0 i).1
  · intro i hi
    rw [he i hi, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mean_bounds hy h i).1 p).ne']
    exact mul_le_mul_of_nonneg_left (hs _ (U_range hp0 hy h i))
      (Real.rpow_pos_of_pos (mean_bounds hz hz0 i).1 q).le
  · intro i hi
    rw [ht i hi]
    have hq0 : 0 < q := by linarith
    apply mul_nonneg (Real.rpow_pos_of_pos (mean_bounds hz hz0 i).1 q).le
    unfold Phi
    rw [sub_self, zero_div, Real.zero_rpow hq0.ne', sub_zero]
    exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (Real.rpow_nonneg hq0.le _)

theorem V_full_bound {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) :
    (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p) +
      (Acoeff p * V p - M p ^ p) * (y 0) ^ p := by
  obtain ⟨z,hz,h1,he⟩ := cone_normalize (by linarith : 0 < p) hy
  have a := power_scale (hy.1 0) hz.2.2
  have b := power_scale (hy.1 0) (boundary_normalized hp hp2 hz h1).1
  have e (i : ℕ) : T y i = y 0 * T z i :=
    (congrArg (fun x => T x i) he).trans (T_scale _ _ _)
  have f (i : ℕ) : y i = y 0 * z i := congrFun he i
  simp_rw [← e] at b
  simp_rw [← f] at a
  rw [a.tsum_eq, b.tsum_eq]
  linarith only [mul_le_mul_of_nonneg_left (V_deficit hp hp2 hz h1) (Real.rpow_nonneg (hy.1 0) p)]

theorem original_threshold {p : ℝ} (hp : 1 < p) (hp2 : p < 2) :
    (∀ x y, (∀ n, 0 ≤ x n) → Tail x y → Summable (fun i => |y i| ^ p) →
      Bound p (M p ^ p) (C x) y) ↔ V p ≤ M p ^ p / Acoeff p := by
  rw [comparison_iff (by linarith : 0 < p) (Bound p (M p ^ p))]
  constructor
  · intro h
    by_contra! hh
    obtain ⟨y,hy,_,he⟩ := (V_criterion hp hp2).mp hh
    exact he.not_ge (h y hy).2
  · intro h y hy
    rw [le_div_iff₀ (coeff_pos hp)] at h
    exact ⟨(boundary_full hp hp2 hy).1, (V_full_bound hp hp2 hy).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (Real.rpow_nonneg (hy.1 0) p)))⟩

theorem V_strict_nonattainment {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hv : V p < M p ^ p / Acoeff p) {y : ℕ → ℝ} (hy : Cone p y) (hne : y ≠ 0) :
    (∑' i, |T y i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  have h0 : 0 < y 0 := by
    by_contra! h
    exact hne (funext fun i => le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h) (hy.1 i))
  rw [lt_div_iff₀ (coeff_pos hp)] at hv
  exact lt_of_le_of_lt (V_full_bound hp hp2 hy) (add_lt_of_neg_right _
    (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos h0 p)))

theorem tail_barrier {p k t : ℝ} (hp : 1 < p) (hk : 2 ≤ k) (ht : 1/p ≤ t) (ht1 : t ≤ 1) :
    k + barrierC p - p*t ≤ (k+barrierC p)*(1-t/k)^p := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hi : 1/p < 1 := by rw [div_lt_one hp0]; exact hp
  have hd : 0 < k-1/p := by linarith
  obtain ⟨hc,_,he⟩ := barrierC_bounds hp
  rw [neg_div] at he
  let z := (t-1/p)/(k-1/p)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ht) hd.le
  have hz1 : z ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hb := one_add_mul_self_le_rpow_one_add (s := -z) (by linarith) hp.le
  rw [← sub_eq_add_neg] at hb
  have fac : 1-t/k = (1-1/(p*k))*(1-z) := by
    have ez : (k-1/p)*z = t-1/p := mul_div_cancel₀ _ hd.ne'
    rw [show 1-1/(p*k) = (k-1/p)/k by field_simp, div_mul_eq_mul_div, mul_sub, mul_one, ez]
    field_simp
    ring
  have hpos : 0 ≤ 1-1/(p*k) := sub_nonneg.mpr ((div_le_one (by positivity : 0 < p*k)).mpr (by nlinarith))
  rw [fac, Real.mul_rpow hpos (by linarith), ← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (lower_barrier hp hk) (Real.rpow_nonneg (by linarith) p))
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ k-1+barrierC p))
  have aux : (k-1+barrierC p)*z ≤ t-1/p := by
    calc
      _ ≤ (k-1/p)*z := mul_le_mul_of_nonneg_right (by linarith) hz
      _ = _ := mul_div_cancel₀ _ hd.ne'
  linarith [mul_le_mul_of_nonneg_left aux hp0.le, mul_one_div_cancel hp0.ne']

theorem tail_sum_lower {p t : ℝ} (hp : 1 < p) (ht : 1/p ≤ t) (ht1 : t ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (h0 : w 0 = 1)
    (hr : ∀ i : ℕ, w (i+1) = w i * (1-t/((N:ℝ)+i+1))^p)
    (hs : Summable w)
    (hl : Tendsto (fun i : ℕ => ((N:ℝ)+i+barrierC p)*w i) atTop (𝓝 0)) :
    (N:ℝ)+barrierC p ≤ (p*t-1)*∑' i, w i := by
  let a (i : ℕ) := ((N:ℝ)+i+barrierC p)*w i
  have hstep (i : ℕ) : a i - a (i+1) ≤ (p*t-1)*w i := by
    have hk : (2:ℝ) ≤ (N:ℝ)+i+1 := by exact_mod_cast (by omega : 2 ≤ N+i+1)
    have b := mul_le_mul_of_nonneg_right (tail_barrier hp hk ht ht1) (hw i)
    unfold a
    rw [hr, Nat.cast_succ]
    linarith
  have hlim : Tendsto a atTop (𝓝 0) := hl
  have hle (m : ℕ) : a 0 - a m ≤ (p*t-1)*∑ i ∈ range m, w i := by
    rw [← sum_range_sub' a m, mul_sum]
    exact sum_le_sum (fun i _ => hstep i)
  have e := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := a 0)).sub hlim)
    (hs.hasSum.tendsto_sum_nat.const_mul (p*t-1)) (Eventually.of_forall hle)
  simpa [a,h0] using e

theorem log_lower8 {x : ℝ} (hx : 1 ≤ x) : 2*((x-1)/(x+1)) ≤ Real.log x := by
  let f (z : ℝ) := Real.log z - 2*((z-1)/(z+1))
  let d (z : ℝ) := (z-1)^2 / (z*(z+1)^2)
  have hd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt f (d z) z := by
    have h : 0 < z := by linarith
    have a := hasDerivAt_id' z
    convert! (Real.hasDerivAt_log h.ne').sub
      (((a.sub_const 1).div (a.add_const 1) (by linarith)).const_mul 2) using 1
    dsimp [d]
    field_simp
    ring
  rcases hx.eq_or_lt with e|e
  · subst x; norm_num
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d e
    (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt) (fun z hz => hd z hz.1.le)
  have hz0 : 0 < z := by linarith [hz.1]
  have a : 0 ≤ d z := by unfold d; positivity
  rw [he,le_div_iff₀ (by linarith : 0 < x-1),zero_mul,show f 1 = 0 by simp [f],sub_zero] at a
  exact sub_nonneg.mp a

theorem log_upper8 {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2*((x-1)/(x+1))+2*((x-1)/(x+1))^3/(3*(1-((x-1)/(x+1))^2)) := by
  let f (z : ℝ) := (z-1)*(z^2+10*z+1)/(6*z*(z+1)) - Real.log z
  let d (z : ℝ) := (z-1)^4 / (6*z^2*(z+1)^2)
  have hd (z : ℝ) (hz : 1 ≤ z) : HasDerivAt f (d z) z := by
    have h : 0 < z := by linarith
    have a := hasDerivAt_id' z
    convert! ((((a.sub_const 1).mul (((a.pow 2).add (a.const_mul 10)).add_const 1)).div
      ((a.const_mul 6).mul (a.add_const 1)) (by change 6*z*(z+1) ≠ 0; positivity)).sub (Real.hasDerivAt_log h.ne')) using 1
    simp only [d, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  rcases hx.eq_or_lt with e|e
  · subst x; norm_num
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d e
    (fun z hz => (hd z hz.1).continuousAt.continuousWithinAt) (fun z hz => hd z hz.1.le)
  have hz0 : 0 < z := by linarith [hz.1]
  have a : 0 ≤ d z := by unfold d; positivity
  rw [he,le_div_iff₀ (by linarith : 0 < x-1),zero_mul,show f 1 = 0 by simp [f],sub_zero] at a
  have h : 0 < x := by linarith
  apply le_trans (sub_nonneg.mp a)
  apply le_of_eq
  rw [show 1-((x-1)/(x+1))^2 = 4*x/(x+1)^2 by field_simp; ring]
  field_simp
  ring

def phiSlope (p u : ℝ) := ((p-1)*u^(p-1)+((p-u)/(p-1))^(p-1))/p

def slopeNum (p u : ℝ) :=
  let v := (p-u)/(p-1)
  u^(p-1)*(1+p*(p-1)*Real.log u) +
    v^(p-1)*(-1+p*(Real.log v + v⁻¹ - 1))

theorem slope_deriv {p u : ℝ} (hp : 1 < p) (hu : 0 < u) (hup : u < p) :
    HasDerivAt (fun x => phiSlope x u) (slopeNum p u / p^2) p := by
  have h0 : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  let v := (p-u)/(p-1)
  have hv : 0 < v := div_pos (sub_pos.mpr hup) hr
  have a := hasDerivAt_id' p
  have r := a.sub_const 1
  have dv : HasDerivAt (fun x : ℝ => (x-u)/(x-1)) ((1-v)/(p-1)) p := by
    convert! (a.sub_const u).div r hr.ne' using 1
    dsimp [v]
    field_simp
  have b := (hasDerivAt_const p u).rpow r hu
  have c := dv.rpow r hv
  convert! ((r.mul b).add c).div a h0.ne' using 1
  simp only [Pi.add_apply, Pi.mul_apply, slopeNum, zero_mul,
    zero_add, one_mul, mul_one]
  have hv' : 0 < (p-u)/(p-1) := hv
  rw [Real.rpow_sub_one hv'.ne' (p-1)]
  rw [← show v = (p-u)/(p-1) from rfl]
  field_simp
  ring

theorem slope_nonneg {p u : ℝ} (hp : 1 < p) (hu : 1 ≤ u) (hup : u < p) :
    0 ≤ slopeNum p u := by
  have h0 : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  let v := (p-u)/(p-1)
  have hv : 0 < v := div_pos (sub_pos.mpr hup) hr
  have hv1 : v ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hl : 0 ≤ Real.log v + v⁻¹ - 1 := by
    linarith [Real.one_sub_inv_le_log_of_pos hv]
  have hu0 : 0 < u := by linarith
  have h1 := mul_nonneg (Real.rpow_nonneg hu0.le (p-1))
    (mul_nonneg (mul_nonneg h0.le hr.le) (Real.log_nonneg hu))
  have h2 := mul_nonneg (Real.rpow_nonneg hv.le (p-1)) (mul_nonneg h0.le hl)
  have h3 := Real.rpow_le_rpow hv.le (hv1.trans hu) hr.le
  change 0 ≤ u^(p-1)*(1+p*(p-1)*Real.log u) +
    v^(p-1)*(-1+p*(Real.log v + v⁻¹ - 1))
  linarith only [h1,h2,h3]


theorem Phi_deriv8 {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (Phi p) (phiSlope p u) u := by
  have h0 : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  have a := hasDerivAt_id' u
  have b := a.rpow_const (p := p) (Or.inr hp.le)
  have c := ((a.const_sub p).div_const (p-1)).rpow_const (p := p) (Or.inr hp.le)
  convert! (b.sub c).const_mul ((p-1)/p^2) using 1
  unfold phiSlope
  field_simp
  ring

theorem Phi_at_one8 {p : ℝ} (hp : 1 < p) : Phi p 1 = 0 := by
  unfold Phi
  rw [div_self (sub_pos.mpr hp).ne', Real.one_rpow, sub_self, mul_zero]

theorem Phi_compare8 {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    (hleft : ∀ x : ℝ, 0 < x → x < 1 → phiSlope q x ≤ phiSlope p x)
    (hright : ∀ x : ℝ, 1 < x → x < p → phiSlope p x ≤ phiSlope q x)
    {u : ℝ} (hu : 0 ≤ u) (hup : u ≤ p) : Phi p u ≤ Phi q u := by
  have hq := hp.trans hpq
  let f (x : ℝ) := Phi q x - Phi p x
  let g (x : ℝ) := phiSlope q x - phiSlope p x
  have hd (x : ℝ) : HasDerivAt f (g x) x :=
    (Phi_deriv8 hq x).sub (Phi_deriv8 hp x)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have he : f 1 = 0 := by simp [f, Phi_at_one8 hp, Phi_at_one8 hq]
  apply sub_nonneg.mp
  change 0 ≤ f u
  rw [← he]
  rcases le_total u 1 with hl|hr
  · have hm : AntitoneOn f (Set.Icc 0 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _) hc.continuousOn
      · exact fun x _ => (hd x).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact sub_nonpos.mpr (hleft x hx.1 hx.2)
    exact hm ⟨hu,hl⟩ ⟨zero_le_one,le_rfl⟩ hl
  · have hm : MonotoneOn f (Set.Icc 1 p) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _) hc.continuousOn
      · exact fun x _ => (hd x).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact sub_nonneg.mpr (hright x hx.1 hx.2)
    exact hm ⟨le_rfl,hp.le⟩ ⟨hr,hup⟩ hr

theorem sign8_upper_aux {v : ℝ} (hv : 1 ≤ v) :
    Real.log v + v⁻¹ - 1 ≤ 3/13 * (v-1) := by
  have hv0 : 0 < v := by linarith
  have hd : 1-((v-1)/(v+1))^2 = 4*v/(v+1)^2 := by field_simp; ring
  have h := log_upper8 hv
  rw [hd] at h
  have e : 3/13 * (v-1) -
      (2*((v-1)/(v+1))+2*((v-1)/(v+1))^3/(3*(4*v/(v+1)^2)) + v⁻¹ - 1)
      = (v-1)*(5*v^2-34*v+65)/(78*v*(v+1)) := by
    field_simp
    ring
  have hn : 0 ≤ 5*v^2-34*v+65 := by nlinarith [sq_nonneg (5*v-17)]
  have hr := div_nonneg (mul_nonneg (sub_nonneg.mpr hv) hn)
    (by positivity : 0 ≤ 78*v*(v+1))
  linarith

theorem sign8_poly {L : ℝ} (hl : 0 ≤ L) (hu : 0 < 1-39*L/100) :
    7/10*L-78*L/(200-39*L)-3*L/(3+8*L) ≤ 0 := by
  have h : 0 < 200-39*L := by linarith
  have ht : 0 ≤ 2184*L^2-5311*L+4140 := by nlinarith [sq_nonneg (4368*L-5311)]
  have he : 7/10*L-78*L/(200-39*L)-3*L/(3+8*L)
      = -(L*(2184*L^2-5311*L+4140))/(10*(200-39*L)*(3+8*L)) := by
    have hx (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        7/10*L-78*L/a-3*L/b = (7*L*a*b-780*L*b-30*L*a)/(10*a*b) := by
      field_simp
      ring
    rw [hx _ _ h (by positivity)]
    congr 1
    ring
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hl ht)) (by positivity)

theorem sign8_log {L : ℝ} (hl : 0 ≤ L) (hu : 0 < 1-39*L/100) :
    Real.log (1-39*L/100) ≤ -(78*L/(200-39*L)) := by
  have h : 0 < 200-39*L := by linarith
  have he := log_lower8 (x := (1-39*L/100)⁻¹) ((one_le_inv₀ hu).mpr (by linarith))
  have ha : 2*(((1-39*L/100)⁻¹-1)/((1-39*L/100)⁻¹+1)) = 78*L/(200-39*L) := by
    have hx (a : ℝ) (ha : 0 < a) :
        2*((a⁻¹-1)/(a⁻¹+1)) = 2*(1-a)/(1+a) := by
      rw [show a⁻¹+1 = (1+a)/a by field_simp]
      field_simp
    rw [hx _ hu]
    apply (div_eq_div_iff (by linarith) h.ne').mpr
    ring
  rw [ha,Real.log_inv] at he
  linarith

theorem sign8_lower_aux {r v L : ℝ} (hr : 3/10 ≤ r) (hv : 1 ≤ v)
    (hl : 0 ≤ L) (h : L ≤ r*(v-1)*(1+L)) : 3*L/(3+8*L) ≤ r * Real.log v := by
  have hr0 : 0 < r := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_lower8 hv) hr0.le)
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  have K := mul_nonneg (mul_nonneg (show 0 ≤ 10*r-3 by linarith) (sub_nonneg.mpr hv)) hl
  linarith

theorem sign8_first {u v r : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 1 ≤ v)
    (hr : 3/10 ≤ r) (he : r*(v-1) = 1-u) :
    u^r * (1+(1+r)*r*Real.log u) ≤ v^r*u := by
  have hv0 : 0 < v := by linarith
  let L := -Real.log u
  have hl : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hu.le hu1.le)
  have hpr : 39/100 ≤ (1+r)*r := by nlinarith
  have hcmp : 1+(1+r)*r*Real.log u ≤ 1-39*L/100 := by
    have ht := mul_le_mul_of_nonneg_right hpr hl
    dsimp [L] at *
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg hu.le _))
  rcases le_or_gt (1-39*L/100) 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu.le _) h) (by positivity)
  have H : L ≤ r*(v-1)*(1+L) := by
    rw [he]
    have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at ht
    have hm := mul_le_mul_of_nonneg_left ht hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne'] at hm
    dsimp [L]
    linarith
  apply (Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hu _) h)
    (mul_pos (Real.rpow_pos_of_pos hv0 _) hu)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' h.ne',
    Real.log_mul (Real.rpow_pos_of_pos hv0 _).ne' hu.ne', Real.log_rpow hu, Real.log_rpow hv0]
  have e : Real.log u = -L := by simp [L]
  rw [e]
  linarith [sign8_poly hl h, sign8_log hl h, sign8_lower_aux hr hv hl H,
    mul_le_mul_of_nonneg_right hr hl]

theorem scalar_sign8 {p u : ℝ} (hp : 13/10 ≤ p) (hu : 0 < u) (hu1 : u < 1) :
    u^(p-1)*(1+p*(p-1)*Real.log u) + ((p-u)/(p-1))^(p-1)*
      (-1+p*(Real.log ((p-u)/(p-1))+((p-u)/(p-1))⁻¹-1)) ≤ 0 := by
  let v := (p-u)/(p-1)
  have hr : 0 < p-1 := by linarith
  have hv : 1 ≤ v := (one_le_div hr).mpr (by linarith)
  have he : (p-1)*(v-1) = 1-u := by unfold v; field_simp; ring
  have h1 := sign8_first hu hu1 hv (show 3/10 ≤ p-1 by linarith) he
  rw [show 1+(p-1)=p by ring] at h1
  have h2 : -1+p*(Real.log v+v⁻¹-1) ≤ -u := by
    have ht := mul_le_mul_of_nonneg_left (sign8_upper_aux hv) (show 0 ≤ p by linarith)
    linarith [mul_nonneg (show 0 ≤ p-1-p*(3/13) by linarith) (sub_nonneg.mpr hv)]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (show 0 ≤ v by linarith) (p-1))
  exact le_trans (add_le_add h1 h3) (by ring_nf; exact le_rfl)


theorem tail_decay {p t k : ℝ} (hp : 1 < p) (ht : 1/p < t) (hu : t ≤ 1)
    (hk : 2 ≤ k) : (1-t/k)^p * (k+p*t) ≤ k := by
  have hk0 : 0 < k := by linarith
  have hx : 0 < 1-t/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have hp0 : 0 < p := by linarith
  have ht0 := (div_lt_iff₀ hp0).mp ht
  have h1 := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) hp0.le
  have h2 : (1-t/k-1)*p = -(p*t/k) := by ring
  rw [Real.rpow_def_of_pos hx]
  calc
    _ ≤ Real.exp (-(p*t/k)) * (k+p*t) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h1.trans_eq h2)) (by linarith)
    _ ≤ k := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (p*t/k)) hk0.le
      rw [add_mul, div_mul_cancel₀ _ hk0.ne', one_mul] at h3
      linarith

theorem tail_weight_summable {p t : ℝ} (hp : 1 < p) (ht : 1/p < t) (ht1 : t ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i : ℕ, w (i+1) = w i * (1-t/((N:ℝ)+i+1))^p) :
    Summable w ∧ Antitone w := by
  have hpos : 0 < p*t-1 := by linarith [(div_lt_iff₀ (by linarith : 0 < p)).mp ht]
  let a (i : ℕ) := ((N:ℝ)+i+1)*w i
  have bound (i : ℕ) : w (i+1)*((N:ℝ)+i+1+p*t) ≤ a i := by
    have hk : (2:ℝ) ≤ (N:ℝ)+i+1 := by exact_mod_cast (by omega : 2 ≤ N+i+1)
    rw [hr, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (tail_decay hp ht ht1 hk) (hw i)).trans_eq (mul_comm _ _)
  constructor
  · apply (summable_nat_add_iff 1).mp
    apply summable_of_sum_range_le (fun i => hw (i+1)) (c := a 0 / (p*t-1))
    intro m
    rw [le_div_iff₀ hpos, sum_mul]
    calc
      _ ≤ ∑ i ∈ range m, (a i - a (i+1)) := by
        apply sum_le_sum
        intro i _
        have he : a (i+1) = ((N:ℝ)+(i+1)+1)*w (i+1) := by simp [a]
        rw [he]
        linarith only [bound i]
      _ ≤ _ := by
        rw [sum_range_sub' a]
        exact sub_le_self _ (mul_nonneg (by positivity) (hw m))
  · apply antitone_nat_of_succ_le
    intro i
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N+i+1)
    have b := bound i
    unfold a at b
    linarith only [b,mul_nonneg (hw (i+1)) (show 0 ≤ p*t by linarith)]

theorem tail_weight_zero {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : Summable w)
    (ha : Antitone w) (c : ℝ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+c)*w i) atTop (𝓝 0) := by
  have hd : Tendsto (fun i : ℕ => i/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have h := hs.hasSum.tendsto_sum_nat
  have lim := (h.sub (h.comp hd)).const_mul (2:ℝ)
  rw [sub_self, mul_zero] at lim
  have wz : Tendsto (fun i : ℕ => (i:ℝ)*w i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i => mul_nonneg (by positivity) (hw i))
    intro i
    have b : (↑(i-i/2) : ℝ) * w i ≤ ∑ j ∈ range (i-i/2), w (i/2+j) := by
      simpa using sum_le_sum (s := range (i-i/2)) (f := fun _ => w i)
        (g := fun j => w (i/2+j)) (fun j hj => ha (by have := mem_range.mp hj; omega))
    have eq := sum_range_add w (i/2) (i-i/2)
    rw [show i/2+(i-i/2) = i by omega] at eq
    have hi : (i:ℝ) ≤ 2*↑(i-i/2) := by exact_mod_cast (by omega : i ≤ 2*(i-i/2))
    change (i:ℝ)*w i ≤ 2*((∑ j ∈ range i, w j)-(∑ j ∈ range (i/2), w j))
    linarith only [eq,b,mul_le_mul_of_nonneg_right hi (hw i)]
  simpa only [add_mul, mul_zero, add_zero] using wz.add (hs.tendsto_atTop_zero.const_mul c)

def tailWeight (p t : ℝ) (N i : ℕ) : ℝ :=
  ∏ j ∈ range i, (1-t/((N:ℝ)+j+1))^p

theorem tail_product_estimate {p t : ℝ} (hp : 1 < p) (ht : 1/p < t) (ht1 : t ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    Summable (tailWeight p t N) ∧
    Tendsto (fun i : ℕ => ((N:ℝ)+i+barrierC p)*tailWeight p t N i) atTop (𝓝 0) ∧
    (N:ℝ)+barrierC p ≤ (p*t-1)*∑' i, tailWeight p t N i := by
  have hw (i : ℕ) : 0 ≤ tailWeight p t N i := by
    apply prod_nonneg
    intro j _
    apply Real.rpow_nonneg
    rw [sub_nonneg, div_le_one (by positivity : (0:ℝ) < N+j+1)]
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) j]
  have hr (i : ℕ) : tailWeight p t N (i+1) =
      tailWeight p t N i * (1-t/((N:ℝ)+i+1))^p := prod_range_succ _ _
  obtain ⟨hs,ha⟩ := tail_weight_summable hp ht ht1 N hN _ hw hr
  have hl : Tendsto (fun i : ℕ => ((N:ℝ)+i+barrierC p)*tailWeight p t N i) atTop (𝓝 0) := by
    have he (i : ℕ) : (N:ℝ)+i+barrierC p = (i:ℝ)+((N:ℝ)+barrierC p) := by ring
    simp_rw [he]
    exact tail_weight_zero hw hs ha ((N:ℝ)+barrierC p)
  exact ⟨hs,hl,tail_sum_lower hp ht.le ht1 N hN _ hw (by simp [tailWeight]) hr hs hl⟩


theorem slope_mvt8 {p q u : ℝ} (hp : 1 < p) (hpq : p < q) (hu : 0 < u) (hl : u < p) :
    ∃ x ∈ Set.Ioo p q, slopeNum x u / x^2 = (phiSlope q u - phiSlope p u)/(q-p) := by
  exact exists_hasDerivAt_eq_slope (fun x => phiSlope x u) (fun x => slopeNum x u / x^2) hpq
    (fun x hx => (slope_deriv (hp.trans_le hx.1) hu (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => slope_deriv (hp.trans hx.1) hu (hl.trans hx.1))

theorem scalar_comparison {p q : ℝ} (hp : 13/10 ≤ p) (hpq : p < q)
    {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ p) : Phi p u ≤ Phi q u := by
  have hp1 : 1 < p := by linarith
  refine Phi_compare8 hp1 hpq ?_ ?_ hu hl
  · intro v hv hv1
    obtain ⟨x,hx,e⟩ := slope_mvt8 hp1 hpq hv (hv1.trans hp1)
    have h : slopeNum x v ≤ 0 := scalar_sign8 (hp.trans hx.1.le) hv hv1
    have a := div_nonpos_of_nonpos_of_nonneg h (sq_nonneg x)
    rw [e,div_le_iff₀ (sub_pos.mpr hpq),zero_mul] at a
    exact sub_nonpos.mp a
  · intro v hv hvp
    obtain ⟨x,hx,e⟩ := slope_mvt8 hp1 hpq (zero_lt_one.trans hv) hvp
    have a := div_nonneg (slope_nonneg (hp1.trans hx.1) hv.le (hvp.trans hx.1)) (sq_nonneg x)
    rw [e,le_div_iff₀ (sub_pos.mpr hpq),zero_mul] at a
    exact sub_nonneg.mp a

theorem V_monotone : MonotoneOn V (Set.Ico (13/10:ℝ) 2) := by
  intro p hp q hq hpq
  rcases hpq.eq_or_lt with e|e
  · rw [e]
  exact V_transport (by linarith [hp.1]) e.le hq.2
    (fun _ hu => scalar_comparison hp.1 e hu.1 hu.2)

def level (p : ℝ) := M p ^ p / Acoeff p
def logLevel (p : ℝ) := -(p-1)*Real.log (p-1) - (2-p)*Real.log p

theorem level_pos {p : ℝ} (hp : 1 < p) : 0 < level p :=
  div_pos (Real.rpow_pos_of_pos (div_pos zero_lt_one (sub_pos.mpr hp)) _) (coeff_pos hp)

theorem level_log {p : ℝ} (hp : 1 < p) : Real.log (level p) = logLevel p := by
  have h : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  have hm : 0 < M p := div_pos zero_lt_one hr
  unfold level logLevel
  rw [Real.log_div (Real.rpow_pos_of_pos hm _).ne' (coeff_pos hp).ne', Real.log_rpow hm]
  unfold Acoeff M
  rw [Real.log_div (Real.rpow_pos_of_pos h _).ne' hr.ne', Real.log_rpow h,
      Real.log_div one_ne_zero hr.ne', Real.log_one]
  ring

theorem level_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt logLevel (Real.log (x/(x-1))-2/x) x := by
  have h : 0 < x := by linarith
  have hr := sub_pos.mpr hx
  have a := hasDerivAt_id' x
  convert! ((((a.sub_const 1).neg).mul ((a.sub_const 1).log hr.ne')).sub
    ((a.const_sub 2).mul (a.log h.ne'))) using 1
  rw [Real.log_div h.ne' hr.ne']
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem level_decreases : StrictAntiOn level (Set.Ico (13/10:ℝ) 2) := by
  intro p hp q hq hpq
  have hp1 : 1 < p := by linarith [hp.1]
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope logLevel
    (fun x => Real.log (x/(x-1))-2/x) hpq
    (fun x h => (level_deriv (hp1.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun x h => level_deriv (hp1.trans h.1))
  have hx1 := hp1.trans hx.1
  have h0 : 0 < x := by linarith
  have hr := sub_pos.mpr hx1
  have a := sign8_upper_aux (v := x/(x-1)) ((one_le_div hr).mpr (by linarith))
  rw [inv_div, show (x-1)/x = 1-1/x by field_simp, show x/(x-1)-1 = 1/(x-1) by field_simp; ring] at a
  have b : (3:ℝ)/13 * (1/(x-1)) < 1/x := by field_simp; linarith [hp.1,hx.1]
  have c : Real.log (x/(x-1))-2/x < 0 := by rw [show 2/x = 1/x+1/x by ring]; linarith
  rw [e, div_lt_iff₀ (sub_pos.mpr hpq), zero_mul] at c
  apply (Real.log_lt_log_iff (level_pos (hp1.trans hpq)) (level_pos hp1)).mp
  rw [level_log (hp1.trans hpq), level_log hp1]
  exact sub_neg.mp c

theorem phase_gap {p q : ℝ} (hp : 13/10 ≤ p) (hpq : p < q) (hq : q < 2) :
    V p - level p < V q - level q := by
  have a : p ∈ Set.Ico (13/10:ℝ) 2 := ⟨hp,hpq.trans hq⟩
  have b : q ∈ Set.Ico (13/10:ℝ) 2 := ⟨hp.trans hpq.le,hq⟩
  linarith [V_monotone a b hpq.le, level_decreases a b hpq]

def continuousBoundHolds (p : ℝ) : Prop :=
  ∀ x y, (∀ n, 0 ≤ x n) → Tail x y → Summable (fun i => |y i| ^ p) →
    Bound p (M p ^ p) (C x) y

theorem propagate_failure {p q : ℝ} (hp : 13/10 ≤ p) (hpq : p < q) (hq : q < 2)
    (h : ¬ continuousBoundHolds p) : ¬ continuousBoundHolds q := by
  have a : 1 < p := by linarith
  have b : level p < V p := lt_of_not_ge (fun he => h ((original_threshold a (hpq.trans hq)).mpr he))
  intro hq'
  have c : V q ≤ level q := (original_threshold (a.trans hpq) hq).mp hq'
  linarith [phase_gap hp hpq hq]

theorem strict_below_valid {p q : ℝ} (hp : 13/10 ≤ p) (hpq : p < q) (hq : q < 2)
    (h : continuousBoundHolds q) {y : ℕ → ℝ} (hy : Cone p y) (hne : y ≠ 0) :
    (∑' i, |T y i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  have a : 1 < p := by linarith
  have b : V q ≤ level q := (original_threshold (a.trans hpq) hq).mp h
  have c : V p < level p := by linarith [phase_gap hp hpq hq]
  exact V_strict_nonattainment a (hpq.trans hq) c hy hne

theorem unique_phase_zero {p q : ℝ} (hp : p ∈ Set.Ico (13/10:ℝ) 2)
    (hq : q ∈ Set.Ico (13/10:ℝ) 2) (a : V p = level p) (b : V q = level q) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · linarith [phase_gap hp.1 h hq.2]
  · exact h
  · linarith [phase_gap hq.1 h hp.2]
theorem small9_log_two : 69/100 < Real.log 2 := by
  have a := log_lower8 (x := 5/4) (by norm_num)
  have b := log_lower8 (x := 128/125) (by norm_num)
  rw [show (2:ℝ) = (5/4)^3*(128/125) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num at *
  linarith

theorem small9_log_ten : 6/5 < Real.log (10/3) := by
  have a := log_lower8 (x := 6/5) (by norm_num)
  have b := log_lower8 (x := (10/3)/(6/5)^6) (by norm_num)
  have he : Real.log ((10/3)/(6/5)^6) = Real.log (10/3)-6*Real.log (6/5) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [he] at b
  norm_num at *
  linarith

theorem small9_log_affine {x c : ℝ} (hx : 0 ≤ x)
    (h : 0 ≤ 6-12*c+(5-18*c)*x-6*c*x^2) :
    Real.log (1+x) ≤ x-c*x^2 := by
  have hu := log_upper8 (x := 1+x) (by linarith)
  have hd : 1-((1+x-1)/(1+x+1))^2 = 4*(1+x)/(1+x+1)^2 := by field_simp; ring
  rw [hd] at hu
  have e : x-c*x^2 -
      (2*((1+x-1)/(1+x+1))+2*((1+x-1)/(1+x+1))^3/(3*(4*(1+x)/(1+x+1)^2)))
      = x^2*(6-12*c+(5-18*c)*x-6*c*x^2)/(6*(1+x)*(1+x+1)) := by
    field_simp
    ring
  have hh := div_nonneg (mul_nonneg (sq_nonneg x) h) (by positivity : 0 ≤ 6*(1+x)*(1+x+1))
  linarith

theorem small9_level {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 13/10) :
    1+16/25*(p-1) < level p := by
  let r := p-1
  have hr : 0 < r := sub_pos.mpr hp
  have hr1 : r ≤ 3/10 := by unfold r; linarith
  have a := Real.log_le_sub_one_of_pos (show 0 < r*(10/3) by positivity)
  rw [Real.log_mul hr.ne' (by norm_num)] at a
  have b := small9_log_affine (c := 41/100) hr.le (by nlinarith)
  have e : 1+r = p := by unfold r; ring
  rw [e] at b
  have c := small9_log_affine (c := 44/100) (x := 16/25*r) (by positivity) (by nlinarith)
  apply (Real.log_lt_log_iff (by linarith : 0 < 1+16/25*(p-1)) (level_pos hp)).mp
  rw [level_log hp]
  change Real.log (1+16/25*r) < -r * Real.log r - (2-p)*Real.log p
  rw [show 2-p = 1-r by linarith]
  have m := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-r)
  have n := mul_lt_mul_of_pos_left
    (show Real.log r < r*(10/3)-1-6/5 by linarith [small9_log_ten]) hr
  have u := mul_le_mul_of_nonneg_left hr1 hr.le
  have v := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
  linarith

theorem small9_log_ratio {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 3/10) :
    Real.log ((25+8*r)/(25-9*r)) ≤ r * Real.log 2 := by
  have hd : 0 < 25-9*r := by linarith
  have he : 0 < 50-r := by linarith
  have hv : 1 ≤ (25+8*r)/(25-9*r) := (one_le_div hd).mpr (by linarith)
  let z := ((25+8*r)/(25-9*r)-1)/((25+8*r)/(25-9*r)+1)
  have hz : z = 17*r/(50-r) := by
    unfold z
    have ha (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        (a/b-1)/(a/b+1) = (a-b)/(a+b) := by
      rw [show a/b+1 = (a+b)/b by field_simp]
      field_simp
    rw [ha _ _ (by positivity) hd, show (25:ℝ)+8*r-(25-9*r) = 17*r by ring,
      show (25:ℝ)+8*r+(25-9*r) = 50-r by ring]
  have h0 : 0 < z := by rw [hz]; positivity
  have h1 : z ≤ 343/1000*r := by rw [hz, div_le_iff₀ he]; nlinarith
  have h2 : z^2 ≤ 11/1000 := by nlinarith [show z ≤ 103/1000 by linarith]
  have h3 : 2*z^3/(3*(1-z^2)) ≤ z/100 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h2 h0.le]
  apply le_trans (log_upper8 hv)
  change 2*z + 2*z^3/(3*(1-z^2)) ≤ _
  linarith [mul_lt_mul_of_pos_left small9_log_two hr]

theorem small9_B {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 13/10) :
    barrierB p ≤ 16/25*(p-1) := by
  let r := p-1
  have hr : 0 < r := sub_pos.mpr hp
  have hr1 : r ≤ 3/10 := by unfold r; linarith
  have ht := small9_log_ratio hr hr1
  have hd : 0 < 25-9*r := by linarith
  rw [Real.log_div (by positivity) hd.ne'] at ht
  have h : (2:ℝ)^(-p) ≤ (25-9*r)/(2*(25+8*r)) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by norm_num), Real.log_div hd.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    unfold r at *
    linarith
  have h2 : (2:ℝ)^(-p) < 1 := h.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  rw [le_div_iff₀ (by positivity)] at h
  unfold barrierB
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  unfold r at h
  linarith

theorem small9 {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 13/10) : V p < level p := by
  have hu := V_upper hp (by linarith)
  linarith [small9_B hp hp1, small9_level hp hp1]


theorem small_barrier9 {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 13/10) :
    1 + barrierB p < level p := by
  linarith [small9_B hp hp1, small9_level hp hp1]


-- A finite witness uses only finite sums even on the output side.
theorem failure_finite_iff {p : ℝ} (hp : 1 < p) :
    (¬ continuousBoundHolds p) ↔
    ∃ (y : ℕ → ℝ) (N m : ℕ), (∀ i, 0 ≤ y i) ∧ Antitone y ∧
      (∀ i ≥ N, y i = 0) ∧
      M p ^ p * (∑ i ∈ range N, |y i| ^ p) < ∑ i ∈ range m, |T y i| ^ p := by
  have hp0 : 0 < p := by linarith
  have hm : 0 ≤ M p := div_nonneg zero_le_one (by linarith)
  have hf {y : ℕ → ℝ} {N : ℕ} (hn : ∀ i ≥ N, y i = 0) :
      HasSum (fun i => |y i| ^ p) (∑ i ∈ range N, |y i| ^ p) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [hn i (le_of_not_gt fun h => hi (mem_range.mpr h)), abs_zero, Real.zero_rpow hp0.ne']
  unfold continuousBoundHolds
  rw [sharp_reduction hp0 (Real.rpow_nonneg hm p)]
  constructor
  · intro h
    by_contra hn
    apply h
    rintro y hy ⟨N,hN⟩
    have hle (m : ℕ) : ∑ i ∈ range m, |T y i| ^ p ≤
        M p ^ p * (∑ i ∈ range N, |y i| ^ p) :=
      le_of_not_gt fun hgt => hn ⟨y,N,m,hy.1,hy.2.1,hN,hgt⟩
    have hs := summable_of_sum_range_le (fun i => Real.rpow_nonneg (abs_nonneg (T y i)) p) hle
    refine ⟨hs, ?_⟩
    rw [(hf hN).tsum_eq]
    exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hle)
  · rintro ⟨y,N,m,hy,ha,hN,hm'⟩ h
    have hb := h y ⟨hy,ha,(hf hN).summable⟩ ⟨N,hN⟩
    rw [← (hf hN).tsum_eq] at hm'
    exact hm'.not_ge ((hb.1.sum_le_tsum (range m)
      (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)).trans hb.2)

theorem finite_power_continuous {p : ℝ} (hp : 0 < p) (y : ℕ → ℝ) (N : ℕ) :
    ContinuousAt (fun q : ℝ => ∑ i ∈ range N, |y i| ^ q) p := by
  induction N with
  | zero => simp only [range_zero, sum_empty]; exact continuousAt_const
  | succ n ih =>
    simp only [sum_range_succ]
    exact ih.add (continuousAt_const.rpow continuousAt_id (Or.inr hp))

theorem failure_open {p : ℝ} (hp : 1 < p) (h : ¬ continuousBoundHolds p) :
    ∀ᶠ q in 𝓝 p, ¬ continuousBoundHolds q := by
  obtain ⟨y,N,m,hy,ha,hN,hm⟩ := (failure_finite_iff hp).mp h
  have hp0 : 0 < p := by linarith
  have hc : ContinuousAt M p := by
    unfold M
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hp.ne')
  have hl := (hc.rpow continuousAt_id (Or.inr hp0)).mul (finite_power_continuous hp0 y N)
  have hr := finite_power_continuous hp0 (T y) m
  filter_upwards [lt_mem_nhds hp, hl.tendsto.eventually_lt hr.tendsto hm] with q hq hgt
  exact (failure_finite_iff hq).mpr ⟨y,N,m,hy,ha,hN,hgt⟩

theorem failure_set_open :
    IsOpen {p : ℝ | 1 < p ∧ p < 2 ∧ ¬ continuousBoundHolds p} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp,hp2,h⟩
  exact (lt_mem_nhds hp).and ((gt_mem_nhds hp2).and (failure_open hp h))


theorem valid_of_left_interval {a b : ℝ} (hb : 1 < b) (hab : a < b)
    (h : ∀ p ∈ Set.Ioo a b, continuousBoundHolds p) : continuousBoundHolds b := by
  by_contra hfail
  have hc : b ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.mp hc
    {p : ℝ | ¬ continuousBoundHolds p} (failure_open hb hfail)
  exact hx (h x hx')


theorem tail_mean9 {p t : ℝ} {c : ℕ → ℝ} (hc : Controls c)
    {N : ℕ} (h : ∀ i ≥ N, c i = t) (i : ℕ) :
    controlMean c (i+N) ^ p = controlMean c N ^ p * tailWeight p t (N+1) i := by
  induction i with
  | zero => simp [tailWeight]
  | succ i ih =>
    have hl : 0 ≤ 1-t/((i+N : ℕ)+2 : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity : (0:ℝ) < (i+N : ℕ)+2)]
      have ht := (hc.1 (i+N)).2
      rw [h _ (Nat.le_add_left _ _)] at ht
      linarith [Nat.cast_nonneg (α := ℝ) (i+N)]
    rw [Nat.succ_add, controlMean, h _ (Nat.le_add_left _ _),
      Real.mul_rpow (controlMean_pos hc _).le hl, ih,
      show ((i+N : ℕ)+2 : ℝ) = ((N+1 : ℕ)+i+1 : ℝ) by push_cast; ring, mul_assoc]
    unfold tailWeight
    rw [prod_range_succ]

theorem tail_cone9 {p t : ℝ} (hp : 1 < p) (ht : 1/p < t) (ht1 : t ≤ 1)
    {c : ℕ → ℝ} (hc : Controls c) {N : ℕ} (h : ∀ i ≥ N, c i = t) :
    Cone p (reconstruct c) := by
  obtain ⟨_,hn,ha⟩ := reconstruct_order hc
  refine ⟨hn, ha, (summable_nat_add_iff (N+1)).mp ?_⟩
  have hs := (tail_product_estimate hp ht ht1 (N+1) (Nat.succ_pos _)).1
  have he (i : ℕ) : |reconstruct c (i+(N+1))| ^ p =
      controlMean c N ^ p * tailWeight p t (N+1) i * (1-t) ^ p := by
    rw [abs_of_nonneg (hn _), ← Nat.add_assoc, reconstruct, h _ (Nat.le_add_left _ _),
      Real.mul_rpow (controlMean_pos hc _).le (sub_nonneg.mpr ht1), tail_mean9 hc h]
  simp_rw [he]
  exact (hs.mul_left _).mul_right _

theorem tail9 {p t : ℝ} (hp : 1 < p) (hp2 : p < 2) (ht : 1/p < t) (ht1 : t ≤ 1)
    (hg : 0 ≤ Phi p (p*t)) {c : ℕ → ℝ} (hc : Controls c)
    {N : ℕ} (h : ∀ i ≥ N, c i = t) :
    (∑ i ∈ range N, controlMean c i ^ p * Phi p (p*c i)) +
      controlMean c N ^ p * (Phi p (p*t)/(p*t-1)*((N:ℝ)+1+barrierC p)) ≤ V p := by
  obtain ⟨hs,_,hl⟩ := tail_product_estimate hp ht ht1 (N+1) (Nat.succ_pos _)
  rw [Nat.cast_succ] at hl
  have ht0 : 0 < p*t-1 := by
    rw [sub_pos, mul_comm]
    exact (div_lt_iff₀ (by linarith : 0 < p)).mp ht
  have hb : Phi p (p*t)/(p*t-1)*((N:ℝ)+1+barrierC p) ≤
      (∑' i, tailWeight p t (N+1) i) * Phi p (p*t) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht0]
    exact (mul_le_mul_of_nonneg_left hl hg).trans_eq (by ring)
  have hy := tail_cone9 hp ht ht1 hc h
  have h0 := (reconstruct_order hc).1
  have ha := objective_le_V hp hp2 hy h0
  unfold objective at ha
  have hu (i : ℕ) : U p (reconstruct c) i = p * c i :=
    congrArg (p * ·) (reconstruct_ratio hc i)
  have hs' := (fundamental_normalized hp hp2 hy h0).summable
  rw [← hs'.sum_add_tsum_nat_add N] at ha
  simp only [reconstruct_mean, hu] at ha
  have e (i : ℕ) : controlMean c (i+N) ^ p * Phi p (p*c (i+N)) =
      controlMean c N ^ p * (tailWeight p t (N+1) i * Phi p (p*t)) := by
    rw [tail_mean9 hc h, h _ (Nat.le_add_left _ _), mul_assoc]
  simp_rw [e] at ha
  rw [tsum_mul_left, tsum_mul_right] at ha
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg (controlMean_pos hc N).le _)) _) ha

theorem lower9 {p t : ℝ} (hp : 1 < p) (hp2 : p < 2) (ht : 1/p < t) (ht1 : t ≤ 1)
    (hg : 0 ≤ Phi p (p*t)) : Phi p (p*t)/(p*t-1)*(1+barrierC p) ≤ V p := by
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr (by linarith)) ht
  have hc : Controls (fun _ => t) := by
    refine ⟨fun _ => ⟨ht0.le, ht1⟩, fun i => ?_⟩
    rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 < (i+2:ℝ)-t), mul_comm t]
    exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  simpa [controlMean] using tail9 hp hp2 ht ht1 hg hc (N := 0) (fun _ _ => rfl)


theorem slope_limit9 {p : ℝ} (hp : 1 < p) :
    Tendsto (fun u : ℝ => Phi p u / (u-1)) (𝓝[>] (1:ℝ)) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp (Phi_deriv8 hp 1)).2
  have he : phiSlope p 1 = 1 := by
    unfold phiSlope
    rw [div_self (sub_pos.mpr hp).ne', Real.one_rpow]
    field_simp
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun u => by simp [slope_def_field, Phi_at_one8 hp])

theorem upper_endpoint9 : level (3/2) < 1 + barrierC (3/2) := by
  have h : (1:ℝ) < 3/2 := by norm_num
  have e := level_log h
  have a : (2:ℝ)*Real.log (level (3/2)) = Real.log (4/3) := by
    rw [e]
    unfold logLevel
    rw [show (3:ℝ)/2-1=1/2 by norm_num,
      show (4:ℝ)/3=1/((1/2)*(3/2)) by norm_num,
      Real.log_div one_ne_zero (show (1/2:ℝ)*(3/2) ≠ 0 by norm_num), Real.log_one,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have b : level (3/2)^2 = (4:ℝ)/3 := by
    apply (Real.log_injOn_pos (by exact pow_pos (level_pos h) _) (by norm_num : (0:ℝ)<4/3))
    rw [Real.log_pow]
    norm_num
    exact a
  unfold barrierC
  norm_num
  nlinarith

theorem right_valid9 (h : 1 + barrierB (13/10) < level (13/10)) :
    ∀ᶠ p in 𝓝 (13/10:ℝ), continuousBoundHolds p := by
  have h1 : (1:ℝ)<13/10 := by norm_num
  have h2 : (13:ℝ)/10<2 := by norm_num
  have hl : ContinuousAt level (13/10) := by
    have a : ContinuousAt logLevel (13/10) := (level_deriv h1).continuousAt
    have he : Tendsto (fun p => Real.exp (logLevel p)) (𝓝 (13/10:ℝ)) (𝓝 (Real.exp (logLevel (13/10)))) := Real.continuous_exp.continuousAt.tendsto.comp a
    rw [← level_log h1, Real.exp_log (level_pos h1)] at he
    apply he.congr'
    filter_upwards [lt_mem_nhds h1] with p hp
    rw [← level_log hp, Real.exp_log (level_pos hp)]
  have hb : ContinuousAt (fun p => 1+barrierB p) (13/10) := by
    have ne : 1-(2:ℝ)^(-(13/10:ℝ)) ≠ 0 :=
      sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).ne'
    unfold barrierB
    fun_prop (disch := first | exact ne | norm_num)
  filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2, hb.eventually_lt hl h] with p hp hq he
  exact (original_threshold hp hq).mpr ((V_upper hp hq).trans he.le)


theorem V_lower9 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    1+barrierC p ≤ V p := by
  have a := slope_limit9 hp
  have h := a.mul_const (1+barrierC p)
  rw [one_mul] at h
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    a.eventually (lt_mem_nhds zero_lt_one)] with u hu hv hf
  change 1 < u at hu
  change u < p at hv
  have hp0 : 0 < p := by linarith
  have e : p*(u/p) = u := mul_div_cancel₀ _ hp0.ne'
  have hg : 0 ≤ Phi p (p*(u/p)) := by
    rw [e]
    change 0 < Phi p u / (u-1) at hf
    rw [lt_div_iff₀ (sub_pos.mpr hu),zero_mul] at hf
    exact hf.le
  have b := lower9 hp hq ((div_lt_div_iff_of_pos_right hp0).mpr hu)
    ((div_le_one hp0).mpr hv.le) hg
  rw [e] at b
  exact b

def goodExponents : Set ℝ := {x | 1 < x ∧ x < 2 ∧ continuousBoundHolds x}
def critical : ℝ := sSup goodExponents

theorem small_valid9 {p : ℝ} (hp : 1 < p) (hu : p ≤ 13/10) : continuousBoundHolds p :=
  (original_threshold hp (by linarith)).mpr (small9 hp hu).le

theorem good_nonempty9 : goodExponents.Nonempty :=
  ⟨13/10, by norm_num, by norm_num, small_valid9 (by norm_num) le_rfl⟩

theorem good_upper9 : (3/2:ℝ) ∈ upperBounds goodExponents := by
  have hf : ¬continuousBoundHolds (3/2) := by
    intro h
    have a : V (3/2) ≤ level (3/2) := (original_threshold (by norm_num) (by norm_num)).mp h
    exact upper_endpoint9.not_ge ((V_lower9 (by norm_num) (by norm_num)).trans a)
  intro p h
  exact le_of_not_gt fun he => propagate_failure (by norm_num) he h.2.1 hf h.2.2

theorem critical_left : 13/10 < critical := by
  have h := right_valid9 (small_barrier9 (by norm_num) le_rfl)
  have ha : ∀ᶠ p in 𝓝[>] (13/10:ℝ), 13/10 < p ∧ p < 2 ∧ continuousBoundHolds p := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by norm_num : (13:ℝ)/10 < 2)), mem_nhdsWithin_of_mem_nhds h] with p hp hq he
    exact ⟨hp,hq,he⟩
  obtain ⟨p,hp,hq,he⟩ := ha.exists
  exact hp.trans_le (le_csSup (s := goodExponents) ⟨_,good_upper9⟩ ⟨by linarith,hq,he⟩)

theorem critical_valid : continuousBoundHolds critical := by
  by_contra h
  have h1 : 1 < critical := by linarith [critical_left]
  have hc : critical ∈ closure goodExponents := csSup_mem_closure good_nonempty9 ⟨_,good_upper9⟩
  exact (mem_closure_iff_frequently.mp hc) ((failure_open h1 h).mono
    (fun _ he hg => he hg.2.2))

theorem critical_right : critical < 3/2 := by
  have h : critical ≤ 3/2 := csSup_le good_nonempty9 good_upper9
  rcases h.eq_or_lt with e|e
  · have ha := critical_valid
    rw [e] at ha
    have a : V (3/2) ≤ level (3/2) := (original_threshold (by norm_num) (by norm_num)).mp ha
    exact False.elim (upper_endpoint9.not_ge ((V_lower9 (by norm_num) (by norm_num)).trans a))
  · exact e

theorem phase_transition {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    continuousBoundHolds p ↔ p ≤ critical := by
  refine ⟨fun h => le_csSup (s := goodExponents) ⟨_,good_upper9⟩ ⟨hp,hq,h⟩, ?_⟩
  intro h
  rcases h.eq_or_lt with he|he
  · rw [he]; exact critical_valid
  by_cases hs : p ≤ 13/10
  · exact small_valid9 hp hs
  by_contra hf
  exact propagate_failure (le_of_not_ge hs) he (by linarith [critical_right]) hf critical_valid

theorem subcritical_strict {p : ℝ} (hp : 1 < p) (h : p < critical)
    {y : ℕ → ℝ} (hy : Cone p y) (hne : y ≠ 0) :
    (∑' i, |T y i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  by_cases hs : p ≤ 13/10
  · exact V_strict_nonattainment hp (by linarith) (small9 hp hs) hy hne
  exact strict_below_valid (le_of_not_ge hs) h (by linarith [critical_right]) critical_valid hy hne

def works (p K : ℝ) := ∀ x y, (∀ n, 0 ≤ x n) → Tail x y →
  Summable (fun i => |y i| ^ p) → Bound p K (C x) y

theorem test_constant9 {p t K : ℝ} (hp : 1 < p) (ht : 1/p < t) (ht1 : t ≤ 1)
    (hk : 0 ≤ K) (h : works p K) : t^p ≤ K * (p*t-1+(1-t)^p) := by
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := lt_trans (one_div_pos.mpr hp0) ht
  let c : ℕ → ℝ := fun _ => t
  have hc : Controls c := by
    refine ⟨fun _ => ⟨ht0.le, ht1⟩, fun i => ?_⟩
    unfold c
    rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) i] : 0 < (i+2:ℝ)-t), mul_comm t]
    exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hy := tail_cone9 hp ht ht1 hc (N := 0) (fun _ _ => rfl)
  have b := ((comparison_iff hp0 (Bound p K)).mp h _ hy).2
  obtain ⟨hs,_,hb⟩ := tail_product_estimate hp ht ht1 1 le_rfl
  let S := ∑' i, tailWeight p t 1 i
  have hw (i : ℕ) : controlMean c i ^ p = tailWeight p t 1 i := by
    simpa [controlMean] using tail_mean9 (p := p) hc (N := 0) (t := t) (fun _ _ => rfl) i
  have he (i : ℕ) : |T (reconstruct c) i| ^ p = tailWeight p t 1 i * t^p := by
    have e : T (reconstruct c) i = controlMean c i * t := by
      rw [T,reconstruct_mean,reconstruct]
      unfold c
      ring
    rw [e, abs_of_pos (mul_pos (controlMean_pos hc _) ht0),
      Real.mul_rpow (controlMean_pos hc _).le ht0.le, hw]
  have hf (i : ℕ) : |reconstruct c (i+1)| ^ p = tailWeight p t 1 i * (1-t)^p := by
    rw [abs_of_nonneg ((reconstruct_order hc).2.1 _), reconstruct,
      Real.mul_rpow (controlMean_pos hc _).le (sub_nonneg.mpr ht1), hw]
  have hy' := (hasSum_nat_add_iff' 1).2 hy.2.2.hasSum
  simp only [hf,sum_range_one,(reconstruct_order hc).1,abs_one,Real.one_rpow] at hy'
  have eq := hy'.unique (hs.hasSum.mul_right ((1-t)^p))
  simp_rw [he] at b
  rw [(hs.hasSum.mul_right (t^p)).tsum_eq, sub_eq_iff_eq_add.mp eq] at b
  have hl : 1 ≤ (p*t-1)*S := by
    norm_num at hb
    exact le_trans (le_add_of_nonneg_right (barrierC_bounds hp).1.le) hb
  have hS : 0 < S := pos_of_mul_pos_right (by linarith : 0 < (p*t-1)*S)
    (by linarith [(div_lt_iff₀ hp0).mp ht])
  apply le_of_mul_le_mul_left _ hS
  change S*t^p ≤ K*(S*(1-t)^p+1) at b
  linarith only [b, mul_le_mul_of_nonneg_left hl hk]

theorem sharp_lower9 {p K : ℝ} (hp : 1 < p) (h : works p K) : M p ^ p ≤ K := by
  have hp0 : 0 < p := by linarith
  have hk : 0 ≤ K := le_trans (show 0 ≤ zetaSeries p from
    tsum_nonneg (fun i => by positivity)) (zeta_original hp0 h)
  have ht : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hc : Continuous (fun t : ℝ => K * (p*t-1+(1-t)^p)) := by
    have hc' := Real.continuous_rpow_const hp0.le
    exact continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const).add
      (hc'.comp (continuous_const.sub continuous_id)))
  have e : (1/p)^p ≤ K * (p*(1/p)-1+(1-1/p)^p) := by
    apply le_of_tendsto_of_tendsto
      ((Real.continuous_rpow_const hp0.le).continuousWithinAt (s := Set.Ioi (1/p)) (x := 1/p))
      (hc.continuousWithinAt (s := Set.Ioi (1/p)) (x := 1/p))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with t a b
    exact test_constant9 hp a b.le hk h
  rw [mul_one_div_cancel hp0.ne', sub_self, zero_add] at e
  rw [show M p = (1/p)/(1-1/p) by unfold M; field_simp,
      Real.div_rpow (by positivity) (sub_pos.mpr ht).le]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)).mpr e

theorem optimal_phase {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    IsLeast {K : ℝ | works p K} (M p ^ p) ↔ p ≤ critical := by
  rw [← phase_transition hp hq]
  exact ⟨fun h => h.1, fun h => ⟨h,fun _ hw => sharp_lower9 hp hw⟩⟩

theorem strict_above9 {p K : ℝ} (hp : 1 < p) (hq : p < 2)
    (h : critical < p) (hw : works p K) : M p ^ p < K := by
  rcases (sharp_lower9 hp hw).eq_or_lt with e|e
  · subst K
    exact False.elim (h.not_ge ((phase_transition hp hq).mp hw))
  · exact e

def bestPower (p : ℝ) := sInf {K | works p K}

theorem best_power_least {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    IsLeast {K | works p K} (bestPower p) := by
  let S := {K | works p K}
  have hp0 : 0 < p := by linarith
  have hne : S.Nonempty := by
    let L := Acoeff p * (1+barrierB p)
    have hL : 0 ≤ L := mul_nonneg (coeff_pos hp).le (add_nonneg zero_le_one (barrierB_bounds hp hq).1)
    refine ⟨M p ^ p + L, (comparison_iff hp0 (Bound p (M p ^ p + L))).mpr ?_⟩
    intro y hy
    obtain ⟨ht,he⟩ := boundary_full hp hq hy
    have a := hy.2.2.le_tsum 0 (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [abs_of_nonneg (hy.1 0)] at a
    have b := mul_nonneg (Real.rpow_nonneg (show 0 ≤ M p from
      div_nonneg zero_le_one (by linarith)) p) (Real.rpow_nonneg (hy.1 0) p)
    refine ⟨ht, ?_⟩
    change _ ≤ _ + (L - M p ^ p) * _ at he
    linarith only [he,b,mul_le_mul_of_nonneg_left a hL]
  have hbd : BddBelow S := ⟨M p ^ p, fun _ h => sharp_lower9 hp h⟩
  refine ⟨?_,fun _ h => csInf_le hbd h⟩
  have hc : bestPower p ∈ closure S := csInf_mem_closure hne hbd
  intro x y hx ht hs
  obtain ⟨k,hk⟩ := id hne
  refine ⟨((show works p k from hk) x y hx ht hs).1, ?_⟩
  apply closure_minimal (t := {K : ℝ | (∑' i, |C x i| ^ p) ≤ K * ∑' i, |y i| ^ p}) _ 
    (isClosed_le continuous_const (continuous_id.mul continuous_const)) hc
  exact fun K hK => ((show works p K from hK) x y hx ht hs).2

theorem best_power_transition {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    (bestPower p = M p ^ p ↔ p ≤ critical) ∧
    (M p ^ p < bestPower p ↔ critical < p) := by
  have h := best_power_least hp hq
  have e : bestPower p = M p ^ p ↔ p ≤ critical := by
    rw [← optimal_phase hp hq]
    exact ⟨fun he => he ▸ h, fun he => h.unique he⟩
  exact ⟨e,fun he => lt_of_not_ge (fun hle => he.ne (e.mpr hle).symm),
    fun he => strict_above9 hp hq he h.1⟩

def bestConstant (p : ℝ) := bestPower p ^ (p⁻¹ : ℝ)

theorem bestConstant_spec {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    0 < bestConstant p ∧ IsLeast {K | 0 ≤ K ∧ works p (K ^ p)} (bestConstant p) := by
  have hm : 0 < M p := div_pos zero_lt_one (sub_pos.mpr hp)
  have h := best_power_least hp hq
  have hb := lt_of_lt_of_le (Real.rpow_pos_of_pos hm p) (sharp_lower9 hp h.1)
  have hp0 : 0 < p := by linarith
  have he : bestConstant p ^ p = bestPower p := Real.rpow_inv_rpow hb.le hp0.ne'
  have hc : 0 < bestConstant p := Real.rpow_pos_of_pos hb _
  refine ⟨hc, ⟨hc.le, by rw [he]; exact h.1⟩, ?_⟩
  intro K hk
  apply (Real.rpow_le_rpow_iff hc.le hk.1 hp0).mp
  rw [he]
  exact h.2 hk.2

theorem theoremA_first :
    13/10 < critical ∧ critical < 3/2 ∧
    ∀ p : ℝ, 1 < p → p < 2 →
      (bestConstant p = M p ↔ p ≤ critical) ∧
      (M p < bestConstant p ↔ critical < p) := by
  refine ⟨critical_left, critical_right, fun p hp hq => ?_⟩
  have hp0 : 0 < p := by linarith
  have hm : 0 < M p := div_pos zero_lt_one (sub_pos.mpr hp)
  have h := best_power_transition hp hq
  have he : bestConstant p ^ p = bestPower p :=
    Real.rpow_inv_rpow ((Real.rpow_pos_of_pos hm p).le.trans
      (sharp_lower9 hp (best_power_least hp hq).1)) hp0.ne'
  have hb := (bestConstant_spec hp hq).1
  rw [← he, Real.rpow_lt_rpow_iff hm.le hb.le hp0] at h
  exact ⟨⟨fun e => h.1.mp (by rw [e]),fun l =>
    (Real.rpow_left_inj hb.le hm.le hp0.ne').mp (h.1.mpr l)⟩,h.2⟩

theorem unique_phase_boundary : ∃! r : ℝ, r ∈ Set.Ioo (13/10:ℝ) (3/2) ∧
    ∀ p : ℝ, 1 < p → p < 2 →
      (bestConstant p = M p ↔ p ≤ r) ∧ (M p < bestConstant p ↔ r < p) := by
  refine ⟨critical, ⟨⟨critical_left,critical_right⟩,theoremA_first.2.2⟩, ?_⟩
  rintro r ⟨⟨hr,hr'⟩,h⟩
  have a := (h r (by linarith) (by linarith)).1.mpr le_rfl
  have b := (theoremA_first.2.2 critical (by linarith [critical_left])
    (by linarith [critical_right])).1.mpr le_rfl
  exact le_antisymm ((theoremA_first.2.2 r (by linarith) (by linarith)).1.mp a)
    ((h critical (by linarith [critical_left]) (by linarith [critical_right])).1.mp b)

theorem subcritical_original {p : ℝ} (hp : 1 < p) (h : p < critical)
    {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) (ht : Tail x y)
    (hs : Summable (fun i => |y i| ^ p)) :
    (∑' i, |C x i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  have hy : y ≠ 0 := by
    intro he
    apply hne
    rw [recover ht,he]
    funext i
    simp [inv]
  rw [(cone_direction hx ht).2]
  exact subcritical_strict hp h ⟨tail_nonneg hx ht,(cone_direction hx ht).1,hs⟩ hy
theorem mean_lower10 {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) (i : ℕ) :
    y (i+1) ≤ C y i := by
  unfold C
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa using sum_le_sum (s := range (i+1)) (f := fun _ => y (i+1)) (g := y)
    (fun j hj => hy.2.1 (mem_range.mp hj).le)

theorem mean_antitone10 {p : ℝ} {y : ℕ → ℝ} (hy : Cone p y) : Antitone (C y) := by
  apply antitone_nat_of_succ_le
  intro i
  apply le_of_mul_le_mul_left _ (show 0 < (i:ℝ)+2 by positivity)
  rw [mean_step]
  linarith [mean_lower10 hy i]

theorem mean_summable10 {p : ℝ} (hp : 1 < p) (hq : p < 2)
    {y : ℕ → ℝ} (hy : Cone p y) : Summable (fun i => C y i ^ p) := by
  have ht := (boundary_full hp hq hy).1
  have hs := ((hasSum_nat_add_iff' 1).2 hy.2.2.hasSum).summable
  have h0 : 0 ≤ p := by linarith
  have a (i : ℕ) : 0 ≤ C y i := (hy.1 _).trans (mean_lower10 hy i)
  refine Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (a i) p) ?_
    ((ht.add hs).mul_left ((2:ℝ)^p))
  intro i
  let b := max |T y i| |y (i+1)|
  have hb : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  have he : C y i ≤ 2*b := by
    have h1 : T y i ≤ b := (le_abs_self _).trans (le_max_left _ _)
    have h2 : y (i+1) ≤ b := (le_abs_self _).trans (le_max_right _ _)
    unfold T at h1
    linarith
  apply le_trans (Real.rpow_le_rpow (a i) he h0)
  rw [Real.mul_rpow (by norm_num) hb]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change b^p ≤ |T y i|^p + |y (i+1)|^p
  rcases le_total |T y i| |y (i+1)| with h|h
  · unfold b
    rw [max_eq_right h]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
  · unfold b
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)

theorem mean_decay10 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ}
    (hy : Cone p y) (c : ℝ) :
    Tendsto (fun i : ℕ => ((i:ℝ)+c)* C y i ^ p) atTop (𝓝 0) := by
  have h (i : ℕ) : 0 ≤ C y i := (hy.1 _).trans (mean_lower10 hy i)
  exact tail_weight_zero (fun i => Real.rpow_nonneg (h i) p) (mean_summable10 hp hq hy)
    (fun i j hij => Real.rpow_le_rpow (h j) (mean_antitone10 hy hij) (by linarith)) c

def pot10 (p : ℝ) (y : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, |T y i| ^ p) - M p ^ p * (∑ i ∈ range (n+1), |y i| ^ p) +
  Acoeff p * (((n:ℝ)+(1+barrierB p))*C y n ^ p)

theorem pot_mono10 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y) :
    Antitone (pot10 p y) := by
  obtain ⟨z,hz,h1,e⟩ := cone_normalize (by linarith : 0 < p) hy
  have eq (n : ℕ) : pot10 p y n = (y 0)^p * pot10 p z n := by
    have a (i : ℕ) : T y i = y 0 * T z i :=
      (congrArg (fun x => T x i) e).trans (T_scale _ _ _)
    have b (i : ℕ) : C y i = y 0 * C z i := by
      calc
        _ = C (fun j => y 0 * z j) i := congrArg (fun x => C x i) e
        _ = _ := by unfold C; rw [← mul_sum]; ring
    have d (i : ℕ) : |y i| ^ p = y 0 ^ p * |z i| ^ p := by
      rw [show y i = y 0 * z i from congrFun e i, abs_mul, abs_of_nonneg (hy.1 0),
        Real.mul_rpow (hy.1 0) (abs_nonneg _)]
    have f (i : ℕ) : |T y i| ^ p = y 0 ^ p * |T z i| ^ p := by
      rw [a, abs_mul, abs_of_nonneg (hy.1 0), Real.mul_rpow (hy.1 0) (abs_nonneg _)]
    unfold pot10
    simp only [d,f,← mul_sum,b,Real.mul_rpow (hy.1 0) (mean_bounds hz h1 n).1.le]
    ring
  apply antitone_nat_of_succ_le
  intro n
  rw [eq,eq n]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hy.1 0) _)
  have g := mul_le_mul_of_nonneg_left (majorant_step
    (affine_majorant hp hq (tangent_g hp hq)) hz h1 n) (coeff_pos hp).le
  rw [mul_add,phi_coord hp hz h1] at g
  unfold pot10
  rw [sum_range_succ (fun i => |T z i| ^ p) n, sum_range_succ (fun i => |z i| ^ p) (n+1)]
  linarith

theorem pot_limit10 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y) :
    Tendsto (pot10 p y) atTop (𝓝 ((∑' i, |T y i| ^ p) - M p ^ p * ∑' i, |y i| ^ p)) := by
  have a := (boundary_full hp hq hy).1.hasSum.tendsto_sum_nat
  have b := hy.2.2.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h := (a.sub (b.const_mul (M p ^ p))).add
    ((mean_decay10 hp hq hy (1+barrierB p)).const_mul (Acoeff p))
  rw [mul_zero,add_zero] at h
  exact h

theorem C_cont10 {u : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (y i))) (n : ℕ) :
    Tendsto (fun j => C (u j) n) atTop (𝓝 (C y n)) :=
  (tendsto_finsetSum (range (n+1)) (fun i _ => h i)).div_const (n+1 : ℝ)

theorem T_cont10 {u : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (y i))) (n : ℕ) :
    Tendsto (fun j => T (u j) n) atTop (𝓝 (T y n)) :=
  (C_cont10 h n).sub (h (n+1))


theorem pot_cont10 {p : ℝ} (hp : 1 < p) {u : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (y i))) (n : ℕ) :
    Tendsto (fun j => pot10 p (u j) n) atTop (𝓝 (pot10 p y n)) := by
  have hr := Real.continuous_rpow_const (q := p) (by linarith)
  have ht (i : ℕ) : Tendsto (fun j => |T (u j) i| ^ p) atTop (𝓝 (|T y i| ^ p)) :=
    hr.continuousAt.tendsto.comp (T_cont10 h i).abs
  have hy (i : ℕ) : Tendsto (fun j => |u j i| ^ p) atTop (𝓝 (|y i| ^ p)) :=
    hr.continuousAt.tendsto.comp (h i).abs
  have hc : Tendsto (fun j => C (u j) n ^ p) atTop (𝓝 (C y n ^ p)) :=
    hr.continuousAt.tendsto.comp (C_cont10 h n)
  exact ((tendsto_finsetSum (range n) (fun i _ => ht i)).sub
    ((tendsto_finsetSum (range (n+1)) (fun i _ => hy i)).const_mul (M p ^ p))).add
      ((hc.const_mul ((n:ℝ)+(1+barrierB p))).const_mul (Acoeff p))


theorem near_max10 {p K : ℝ} (hp : 1 < p) (hq : p < 2) (hk : K < bestPower p) :
    ∃ u : ℕ → ℝ, Cone p u ∧ (∑' i, |u i| ^ p) = 1 ∧
      K < (∑' i, |T u i| ^ p) ∧ (∑' i, |T u i| ^ p) ≤ bestPower p := by
  have hp0 : 0 < p := by linarith
  have hbest := best_power_least hp hq
  have hh : ∃ y, Cone p y ∧ K * (∑' i, |y i| ^ p) < (∑' i, |T y i| ^ p) := by
    by_contra! h
    apply hk.not_ge
    apply hbest.2
    apply (comparison_iff hp0 (Bound p K)).mpr
    intro y hy
    exact ⟨(boundary_full hp hq hy).1,h y hy⟩
  obtain ⟨y,hy,hlt⟩ := hh
  have h0 : 0 < y 0 := by
    by_contra! h
    have he (i : ℕ) : y i = 0 :=
      le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h) (hy.1 i)
    have ht (i : ℕ) : T y i = 0 := by simp [T,C,he]
    simp [ht,he,Real.zero_rpow hp0.ne'] at hlt
  let S := ∑' i, |y i| ^ p
  have hs : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr h0.ne') p)
    (hy.2.2.le_tsum 0 (fun i _ => Real.rpow_nonneg (abs_nonneg _) _))
  let c := (S⁻¹) ^ (p⁻¹ : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hs) _
  have ec : c ^ p = S⁻¹ := Real.rpow_inv_rpow (inv_pos.mpr hs).le hp0.ne'
  let u := fun i => c * y i
  have hu : Cone p u := cone_scale hc.le hy
  have hn : (∑' i, |u i| ^ p) = 1 := by
    exact (power_scale hc.le hy.2.2).tsum_eq.trans
      (show c ^ p * S = 1 by rw [ec, inv_mul_cancel₀ hs.ne'])
  refine ⟨u,hu,hn,?_,?_⟩
  · have ht := (power_scale hc.le (boundary_full hp hq hy).1).tsum_eq
    simp_rw [← T_scale] at ht
    rw [show (∑' i, |T u i| ^ p) = c ^ p * ∑' i, |T y i| ^ p from ht, ec,
      inv_mul_eq_div, lt_div_iff₀ hs]
    exact hlt
  · have b := ((comparison_iff hp0 (Bound p (bestPower p))).mp hbest.1 u hu).2
    rwa [hn, mul_one] at b

theorem exists_max10 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    ∃ u : ℕ → ℕ → ℝ, (∀ j, Cone p (u j)) ∧ (∀ j, (∑' i, |u j i| ^ p) = 1) ∧
      Tendsto (fun j => ∑' i, |T (u j) i| ^ p) atTop (𝓝 (bestPower p)) := by
  obtain ⟨v,_,hv,hl⟩ := exists_seq_strictMono_tendsto (bestPower p)
  choose u hu hn ha hb using fun j => near_max10 hp hq (hv j)
  exact ⟨u,hu,hn,tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun j => (ha j).le) hb⟩


theorem subsequence10 {p : ℝ} (hp : 1 < p) (u : ℕ → ℕ → ℝ)
    (hu : ∀ j, Cone p (u j)) (hn : ∀ j, (∑' i, |u j i| ^ p) = 1) :
    ∃ y : ℕ → ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, Tendsto (fun j => u (f j) i) atTop (𝓝 (y i))) ∧
      Cone p y ∧ (∑' i, |y i| ^ p) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  let K : Set (ℕ → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem (j : ℕ) : u j ∈ K := by
    intro i _
    refine ⟨(hu j).1 i, (Real.rpow_le_rpow_iff ((hu j).1 i) zero_le_one hp0).mp ?_⟩
    have h := (hu j).2.2.le_tsum i (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [hn j, abs_of_nonneg ((hu j).1 i)] at h
    rwa [Real.one_rpow]
  obtain ⟨y,hy,f,hf,hl⟩ := hK.tendsto_subseq hmem
  have ht (i : ℕ) : Tendsto (fun j => u (f j) i) atTop (𝓝 (y i)) :=
    tendsto_pi_nhds.mp hl i
  have ha : Antitone y := fun i j hij => le_of_tendsto_of_tendsto (ht j) (ht i)
    (Eventually.of_forall (fun k => (hu (f k)).2.1 hij))
  have hb (N : ℕ) : ∑ i ∈ range N, |y i| ^ p ≤ 1 := by
    have hc (i : ℕ) : Tendsto (fun j => |u (f j) i| ^ p) atTop (𝓝 (|y i| ^ p)) :=
      (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp (ht i).abs
    refine le_of_tendsto (tendsto_finsetSum (range N) (fun i _ => hc i)) ?_
    exact Eventually.of_forall fun j =>
      ((hu (f j)).2.2.sum_le_tsum (range N) (fun i _ =>
        Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (hn (f j))
  have hs := summable_of_sum_range_le (fun i => Real.rpow_nonneg (abs_nonneg (y i)) p) hb
  exact ⟨y,f,hf,ht,⟨fun i => (hy i (Set.mem_univ _)).1, ha, hs⟩,
    le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩


theorem attainment10 {p : ℝ} (hc : critical < p) (hq : p < 2) :
    ∃ y, Cone p y ∧ (∑' i, |y i| ^ p) = 1 ∧ (∑' i, |T y i| ^ p) = bestPower p := by
  have hp : 1 < p := by linarith [critical_left]
  obtain ⟨u,hu,hn,hm⟩ := exists_max10 hp hq
  obtain ⟨y,f,hf,hy,hyc,hyn⟩ := subsequence10 hp u hu hn
  have bound (n : ℕ) : bestPower p - M p ^ p ≤ pot10 p y n := by
    apply le_of_tendsto_of_tendsto ((hm.comp hf.tendsto_atTop).sub_const (M p ^ p))
      (pot_cont10 hp (u := fun j => u (f j)) hy n)
    apply Eventually.of_forall
    intro j
    have a := pot_limit10 hp hq (hu (f j))
    rw [hn, mul_one] at a
    exact le_of_tendsto a ((eventually_ge_atTop n).mono fun i hi =>
      pot_mono10 hp hq (hu (f j)) hi)
  have g := ge_of_tendsto (pot_limit10 hp hq hyc) (Eventually.of_forall bound)
  have b := ((comparison_iff (by linarith : 0 < p) (Bound p (bestPower p))).mp
    (best_power_least hp hq).1 y hyc).2
  have h := (best_power_transition hp hq).2.mpr hc
  have e : (∑' i, |y i| ^ p) = 1 := by
    by_contra hn'
    have d := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_le_of_ne hyn hn'))
    linarith
  rw [e,mul_one] at b g
  exact ⟨y,hyc,e,by linarith⟩

theorem attainment_original10 {p : ℝ} (hc : critical < p) (hq : p < 2) :
    ∃ x y, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ Tail x y ∧ Summable (fun i => |y i| ^ p) ∧
      (∑' i, |y i| ^ p) = 1 ∧ Summable (fun i => |C x i| ^ p) ∧
      (∑' i, |C x i| ^ p) = bestConstant p ^ p := by
  have hp : 1 < p := by linarith [critical_left]
  have hp0 : 0 < p := by linarith
  obtain ⟨y,hy,hn,he⟩ := attainment10 hc hq
  obtain ⟨hs,x,hx,ht,eq⟩ := (cone_iff hp0 y).mp hy
  have hb := lt_trans (Real.rpow_pos_of_pos (div_pos zero_lt_one (sub_pos.mpr hp)) p)
    ((best_power_transition hp hq).2.mpr hc)
  refine ⟨x,y,hx,?_,ht,hs,hn,by rw [eq]; exact (boundary_full hp hq hy).1,?_⟩
  · intro hz
    rw [← eq,hz] at he
    simp [C, Real.zero_rpow hp0.ne'] at he
    exact hb.ne he
  · rw [eq,he,bestConstant,Real.rpow_inv_rpow hb.le hp0.ne']
theorem slope11 {p u : ℝ} (hp : 1 < p) (hq : p < 3/2) (hu : 1 ≤ u) (hv : u ≤ p) :
    phiSlope p u ≤ 1 - (u-1)/2 := by
  have hr : 0 < p-1 := by linarith
  have h0 : 0 < p := by linarith
  have h (x : ℝ) (hx : 0 ≤ x) : x^(p-1) ≤ 1+(p-1)*(x-1) := by
    have a := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) hr.le (by linarith)
    rwa [show 1+(x-1) = x by ring] at a
  have a := mul_le_mul_of_nonneg_left (h u (by linarith)) hr.le
  have b := h ((p-u)/(p-1)) (div_nonneg (sub_nonneg.mpr hv) hr.le)
  rw [mul_sub, mul_div_cancel₀ _ hr.ne'] at b
  unfold phiSlope
  apply (div_le_iff₀ h0).mpr
  linarith [mul_nonneg (mul_nonneg h0.le (show 0 ≤ 3/2-p by linarith)) (sub_nonneg.mpr hu)]

theorem divergent_step11 {p K k t : ℝ} (hp : 1 < p) (hk : 2 ≤ k) (hd : p*K ≤ k)
    (ht : t ≤ 1) (hu : t ≤ 1/p+K/k) :
    k-1-p*K ≤ (k-p*K)*(1-t/k)^p := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hc := one_add_mul_self_le_rpow_one_add (s := -(t/k))
    (by linarith [(div_le_one hk0).mpr (show t ≤ k by linarith)]) hp.le
  rw [← sub_eq_add_neg] at hc
  have he : k-1-p*K+(p*K)^2/k^2 = (k-p*K)*(1+p*(-((1/p+K/k)/k))) := by
    field_simp
    ring
  calc
    _ ≤ k-1-p*K+(p*K)^2/k^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (neg_le_neg (div_le_div_of_nonneg_right hu hk0.le)) hp0.le))
      hc) (sub_nonneg.mpr hd)

theorem divergent11 {p K : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ}
    (hy : Cone p y) (h : y 0 = 1)
    (hr : ∀ᶠ i in atTop, ratio y i ≤ 1/p + K/(i+2:ℝ)) : False := by
  let f (i : ℕ) := ((i:ℝ)+(1-p*K))*C y i ^ p
  have hd : Tendsto f atTop (𝓝 0) := mean_decay10 hp hq hy _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (p*K))))
  have hpos : 0 < f N := mul_pos (by linarith [(hN N le_rfl).2])
    (Real.rpow_pos_of_pos (mean_bounds hy h N).1 _)
  have step (i : ℕ) (hi : N ≤ i) : f i ≤ f (i+1) := by
    obtain ⟨ht,hk⟩ := hN i hi
    have h1 := (ratio_range hy h i).2
    have k0 : 2 ≤ (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have a := divergent_step11 hp k0 (by linarith : p*K ≤ (i:ℝ)+2) h1 ht
    have h2 : 0 ≤ 1-ratio y i/(i+2:ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    unfold f
    rw [ratio_step y i _ (ratio_formula hy h i), Real.mul_rpow (mean_bounds hy h i).1.le h2,
      Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right a (Real.rpow_nonneg (mean_bounds hy h i).1.le p)]
  apply hpos.not_ge
  apply ge_of_tendsto hd
  filter_upwards [eventually_ge_atTop N] with i hi
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (step n hn)


theorem opt_ratio11 {p k b t : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (hb : k ≤ b) (ht : t ≤ 1)
    (hm : ∀ s ∈ Set.Icc (0:ℝ) 1, Phi p (p*s) + b*(1-s/k)^p ≤
      Phi p (p*t) + b*(1-t/k)^p) : t ≤ 1/p + 2/k := by
  let a := 1/p + 2/k
  let F (s : ℝ) := Phi p (p*s) + b*(1-s/k)^p
  let d (s : ℝ) := phiSlope p (p*s)*p + b*(-(1/k)*p*(1-s/k)^(p-1))
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hd (s : ℝ) : HasDerivAt F (d s) s := by
    have z := hasDerivAt_id' s
    have f := (Phi_deriv8 hp (p*s)).comp s (z.const_mul p)
    have g := ((z.div_const k).const_sub 1).rpow_const (p := p) (Or.inr hp.le)
    simpa only [mul_one,Function.comp_def,F,d] using! f.add (g.const_mul b)
  by_contra! h
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F d (show a < t from h)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have ha' : a < t := h
  have hpos : 0 ≤ d x := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (hm a ⟨ha.le,ha'.le.trans ht⟩)) (sub_nonneg.mpr ha'.le)
  have xl := mul_lt_mul_of_pos_left hx.1 hp0
  unfold a at xl
  rw [mul_add,mul_one_div,div_self hp0.ne'] at xl
  have xu := hx.2.trans_le ht
  have xp := ha.trans hx.1
  have hl := slope11 hp hq (show 1 ≤ p*x by linarith [show 0 < p*(2/k) by positivity])
    (mul_le_of_le_one_right hp0.le xu.le)
  have hs : phiSlope p (p*x) < 1-x/k := by
    have h1 := div_lt_div_of_pos_right (xu.trans hp) hk0
    simp only [div_eq_mul_inv] at xl h1 ⊢
    linarith
  have hv : 0 < 1-x/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have h2 := Real.rpow_le_rpow_of_exponent_ge hv
    (sub_le_self 1 (div_nonneg xp.le hk0.le)) (by linarith : p-1 ≤ 1)
  rw [Real.rpow_one] at h2
  have h3 := mul_le_mul_of_nonneg_left ((one_le_div hk0).mpr hb)
    (Real.rpow_nonneg hv.le (p-1))
  rw [mul_one] at h3
  have h4 := mul_lt_mul_of_pos_right ((hs.trans_le h2).trans_le h3) hp0
  unfold d at hpos
  simp only [div_eq_mul_inv] at hpos h4
  linarith

theorem bellman_strict11 {p : ℝ} (hp : 1 < p) (hq : p < 3/2)
    (hb : bellmanValue p 0 ≤ M p ^ p / Acoeff p)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    (∑' i, |T y i| ^ p) < M p ^ p * (∑' i, |y i| ^ p) := by
  have h2 : p < 2 := by linarith
  have hm := bellmanValue_majorant hp h2
  rcases hb.eq_or_lt with e|l
  · have a := (majorant_bound hp hm hy h).2
    have b := (eq_div_iff (coeff_pos hp).ne').mp e
    by_contra! hn
    have he := le_antisymm (by linarith : (∑' i, |T y i| ^ p) ≤ M p ^ p * (∑' i, |y i| ^ p)) hn
    apply divergent11 (K := 2) hp h2 hy h
    apply Eventually.of_forall
    intro i
    have hl := (bellmanValue_bounds hp h2 (i+1)).1
    rw [Nat.cast_succ] at hl
    apply opt_ratio11 hp hq (by linarith [Nat.cast_nonneg (α := ℝ) i])
      (b := bellmanValue p (i+1)) (by linarith [(barrierC_bounds hp).1]) (ratio_range hy h i).2
    rw [majorant_rigidity hp hm e hy h he i]
    exact hm.2 i
  · exact strict_deficit hp hm l hy h

theorem strong11 {p : ℝ} (hp : 1 < p) (u : ℕ → ℕ → ℝ)
    (hu : ∀ j, Cone p (u j)) (hn : ∀ j, (∑' i, |u j i| ^ p) = 1)
    {y : ℕ → ℝ} (hy : Cone p y) (he : (∑' i, |y i| ^ p) = 1)
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (y i))) :
    Tendsto (fun j => ∑' i, |u j i - y i| ^ p) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  let d (j i : ℕ) := |u j i - y i| ^ p
  let b (j i : ℕ) := |u j i| ^ p + |y i| ^ p
  have hd (j i : ℕ) : 0 ≤ d j i := Real.rpow_nonneg (abs_nonneg _) _
  have hb (j i : ℕ) : d j i ≤ b j i := by
    unfold b d
    rw [abs_of_nonneg ((hu j).1 i), abs_of_nonneg (hy.1 i)]
    rcases le_total (y i) (u j i) with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      exact (Real.rpow_le_rpow (sub_nonneg.mpr l) (sub_le_self _ (hy.1 i)) hp0.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (hy.1 i) _))
    · rw [abs_of_nonpos (sub_nonpos.mpr l), neg_sub]
      exact (Real.rpow_le_rpow (sub_nonneg.mpr l) (sub_le_self _ ((hu j).1 i)) hp0.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ((hu j).1 i) _))
  have hs (j : ℕ) : HasSum (b j) (1+1) :=
    ((hn j) ▸ (hu j).2.2.hasSum : HasSum (fun i => |u j i| ^ p) 1).add
      (he ▸ hy.2.2.hasSum : HasSum (fun i => |y i| ^ p) 1)
  have H (j N : ℕ) : (∑ i ∈ range N, (b j i - d j i)) ≤ 1+1 - ∑' i, d j i := by
    have sd := Summable.of_nonneg_of_le (hd j) (hb j) (hs j).summable
    have a := (hs j).sub sd.hasSum
    rw [← a.tsum_eq]
    exact a.summable.sum_le_tsum _ fun i _ => sub_nonneg.mpr (hb j i)
  have hr := Real.continuous_rpow_const hp0.le
  have ht (i : ℕ) : Tendsto (fun j => b j i - d j i) atTop (𝓝 (|y i|^p + |y i|^p)) := by
    have a : Tendsto (fun j => |u j i| ^ p) atTop (𝓝 (|y i|^p)) :=
      hr.continuousAt.tendsto.comp (h i).abs
    have c : Tendsto (fun j => d j i) atTop (𝓝 (|y i-y i|^p)) :=
      hr.continuousAt.tendsto.comp ((h i).sub_const (y i)).abs
    simpa only [sub_self, abs_zero, Real.zero_rpow hp0.ne', sub_zero] using
      (a.add_const (|y i|^p)).sub c
  have hy1 : HasSum (fun i => |y i| ^ p) 1 := he ▸ hy.2.2.hasSum
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (tsum_nonneg (hd j))
  · intro a ha
    obtain ⟨N,hN⟩ := ((hy1.add hy1).tendsto_sum_nat.eventually
      (lt_mem_nhds (show (1:ℝ)+1-a < 1+1 by linarith))).exists
    have hl := tendsto_finsetSum (range N) (fun i _ => ht i)
    filter_upwards [hl.eventually (lt_mem_nhds hN)] with j hj
    change (∑' i, d j i) < a
    linarith [H j N]

theorem compact_extremizers11 {p : ℝ} (hc : critical < p) (hq : p < 2)
    (u : ℕ → ℕ → ℝ) (hu : ∀ j, Cone p (u j)) (hn : ∀ j, (∑' i, |u j i| ^ p) = 1)
    (hm : Tendsto (fun j => ∑' i, |T (u j) i| ^ p) atTop (𝓝 (bestPower p))) :
    ∃ y : ℕ → ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧ Cone p y ∧
      (∑' i, |y i| ^ p) = 1 ∧ (∑' i, |T y i| ^ p) = bestPower p ∧
      Tendsto (fun j => ∑' i, |u (f j) i - y i| ^ p) atTop (𝓝 0) := by
  have hp : 1 < p := by linarith [critical_left]
  obtain ⟨y,f,hf,hy,hyc,hyn⟩ := subsequence10 hp u hu hn
  have bound (n : ℕ) : bestPower p - M p ^ p ≤ pot10 p y n := by
    apply le_of_tendsto_of_tendsto ((hm.comp hf.tendsto_atTop).sub_const (M p ^ p))
      (pot_cont10 hp (u := fun j => u (f j)) hy n)
    apply Eventually.of_forall
    intro j
    have a := pot_limit10 hp hq (hu (f j))
    rw [hn, mul_one] at a
    exact le_of_tendsto a ((eventually_ge_atTop n).mono fun i hi =>
      pot_mono10 hp hq (hu (f j)) hi)
  have g := ge_of_tendsto (pot_limit10 hp hq hyc) (Eventually.of_forall bound)
  have b := ((comparison_iff (by linarith : 0 < p) (Bound p (bestPower p))).mp
    (best_power_least hp hq).1 y hyc).2
  have h := (best_power_transition hp hq).2.mpr hc
  have e : (∑' i, |y i| ^ p) = 1 := by
    by_contra hn'
    have d := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_le_of_ne hyn hn'))
    linarith
  rw [e,mul_one] at b g
  exact ⟨y,f,hf,hyc,e,by linarith,
    strong11 hp (fun j => u (f j)) (fun j => hu (f j)) (fun j => hn (f j)) hyc e hy⟩

theorem tangent11 {x y p : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^p + p * x^(p-1) * (y-x) ≤ y^p := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p-1 ≠ 0)]
    simpa using Real.rpow_nonneg hy p
  have b := one_add_mul_self_le_rpow_one_add (s := y/x-1)
    (by linarith [div_nonneg hy h.le]) hp.le
  rw [show 1+(y/x-1) = y/x by ring, Real.div_rpow hy h.le,
    le_div_iff₀ (Real.rpow_pos_of_pos h p)] at b
  rw [Real.rpow_sub_one h.ne']
  field_simp at b ⊢
  linarith only [b]

theorem hardy_step11 {p x y z : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (n : ℝ) (hn : 0 ≤ n) (he : (n+1)*x = n*z+y) :
    x^p + p/(p-1)*((n+1)*x^p) ≤ (p/(p-1))^p * y^p + p/(p-1)*(n*z^p) := by
  let r := p/(p-1)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hr' : r*(p-1) = p := div_mul_cancel₀ _ (by linarith)
  have a := tangent11 hp hx (mul_nonneg hr.le hy)
  rw [Real.mul_rpow hr.le hy] at a
  have b := mul_le_mul_of_nonneg_left (tangent11 hp hx hz) (mul_nonneg hr.le hn)
  have c : x^(p-1)*x=x^p := by
    rw [← Real.rpow_add_one' hx (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  change x^p + r*((n+1)*x^p) ≤ r^p * y^p + r*(n*z^p)
  linarith only [a,b,congrArg (fun v => r*p*x^(p-1)*v) he,
    congrArg (fun v => x^p*v) hr',congrArg (fun v => (p-r*p)*v) c]

theorem hardy_prefix11 {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : Cone p y) (N : ℕ) :
    ∑ i ∈ range N, C y i ^ p ≤ (p/(p-1))^p * ∑ i ∈ range N, |y i| ^ p := by
  let a (i : ℕ) := p/(p-1)*((i:ℝ)*(C y (i-1))^p)
  have h (i : ℕ) : 0 ≤ C y i := (hy.1 _).trans (mean_lower10 hy i)
  have step (i : ℕ) : C y i ^ p ≤ (p/(p-1))^p * |y i| ^ p + (a i - a (i+1)) := by
    have e : (i+1 : ℝ)*C y i = i*C y (i-1) + y i := by
      cases i with
      | zero => simp [C]
      | succ n => simpa [Nat.cast_succ, add_assoc, one_add_one_eq_two] using mean_step y n
    unfold a
    rw [abs_of_nonneg (hy.1 i), Nat.add_sub_cancel, Nat.cast_succ]
    linarith only [hardy_step11 hp (h i) (hy.1 i) (h _) i (Nat.cast_nonneg _) e]
  have hs := sum_le_sum (s := range N) (fun i _ => step i)
  rw [sum_add_distrib, ← mul_sum, sum_range_sub' a, show a 0 = 0 by simp [a]] at hs
  have hn : 0 ≤ a N := mul_nonneg (div_nonneg (by linarith) (by linarith))
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (h _) p))
  linarith only [hs,hn]

theorem finite_error11 {p K : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hn : 0 < N)
    (hk : M p ^ p ≤ K) (hf : ∀ z, Cone p z → (∀ i ≥ N, z i = 0) → Bound p K (T z) z) :
    bestPower p - K ≤ Acoeff p * (1+barrierB p) * (p/(p-1))^p / (∑ i ∈ range N, 1 / (i+1 : ℝ)) := by
  let L := Acoeff p * (1+barrierB p)
  have hb := (barrierB_bounds hp hq).1
  have hl : 0 ≤ L := mul_nonneg (coeff_pos hp).le (add_nonneg zero_le_one hb)
  let H := ∑ i ∈ range N, 1 / (i+1 : ℝ)
  have hh : 0 < H := sum_pos (fun i _ => by positivity) (nonempty_range_iff.mpr hn.ne')
  by_contra! hc
  obtain ⟨y,hy,hm,hg,_⟩ := near_max10 hp hq (show K + L * (p/(p-1))^p / H < bestPower p by
    unfold L H; linarith)
  let R := ∑' i, |T y i| ^ p
  have step (n : ℕ) (hn' : n ∈ range N) :
      (R-K)*(1/(n+1 : ℝ)) ≤ L * C y n ^ p := by
    have he : R - M p ^ p * 1 ≤ pot10 p y n := by
      rw [← hm]
      exact le_of_tendsto (pot_limit10 hp hq hy)
        ((eventually_ge_atTop n).mono fun i hi => pot_mono10 hp hq hy hi)
    unfold pot10 at he
    let z := cut y (n+1)
    have b := hf z (cut_cone hy _) (fun i hi => if_neg (by have := mem_range.mp hn'; omega))
    have zz : (∑' i, |z i| ^ p) = ∑ i ∈ range (n+1), |y i| ^ p := by
      rw [tsum_eq_sum (s := range (n+1)) (fun i hi => by
        unfold z cut
        rw [if_neg (fun h => hi (mem_range.mpr h)), abs_zero, Real.zero_rpow (by linarith : p ≠ 0)])]
      exact sum_congr rfl (fun i hi => by unfold z cut; rw [if_pos (mem_range.mp hi)])
    have bz := (b.1.sum_le_tsum (range n) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)).trans b.2
    rw [zz, sum_congr (s₂ := range n) (g := fun i => |T y i|^p) rfl
      (fun i hi => by rw [show T z i = T y i from cut_agrees y (Nat.succ_lt_succ (mem_range.mp hi))])] at bz
    have a := hy.2.2.sum_le_tsum (range (n+1)) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [hm] at a
    have l := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hk)
    have c := mul_nonneg (mul_nonneg (mul_nonneg (coeff_pos hp).le hb) (Nat.cast_nonneg (α := ℝ) n))
      (Real.rpow_nonneg ((hy.1 _).trans (mean_lower10 hy n)) p)
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    unfold L
    linarith only [he,bz,l,c]
  have a := sum_le_sum step
  rw [← mul_sum, ← mul_sum] at a
  have b := hy.2.2.sum_le_tsum (range N) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [hm] at b
  have hr : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have d := (hardy_prefix11 hp hy N).trans (mul_le_of_le_one_right (Real.rpow_pos_of_pos hr p).le b)
  have e : R-K ≤ L * (p/(p-1))^p / H :=
    (le_div_iff₀ hh).mpr (a.trans (mul_le_mul_of_nonneg_left d hl))
  change K + _ < R at hg
  linarith

theorem one_add_barrierB11 {p : ℝ} (hp : 1 < p) : 1 + barrierB p ≤ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := (1:ℝ)) (by norm_num) hp.le
  rw [mul_one, show (1:ℝ)+1 = 2 by norm_num] at h
  have hh : 1 < (2:ℝ)^p := by linarith
  have ha : 0 < 1-((2:ℝ)^p)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hh)
  have hb : (1+p)*((2:ℝ)^p)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact h
  unfold barrierB
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have hc : p / (1-((2:ℝ)^p)⁻¹) ≤ 1+p := by
    rw [div_le_iff₀ ha]
    linarith
  linarith

theorem compare11 {p : ℝ} (hp : 1 < p) (_hp2 : p < 2) :
    Acoeff p * (1+barrierB p) * (p/(p-1))^p ≤ p * (p/(p-1))^(p+1) := by
  have h0 : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  have hq := div_pos h0 hr
  have ha : Acoeff p ≤ p/(p-1) := by
    unfold Acoeff
    apply div_le_div_of_nonneg_right _ hr.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp.le
      (show 2-p ≤ 1 by linarith)
  rw [Real.rpow_add_one hq.ne']
  calc
    _ ≤ (p/(p-1)*p)*(p/(p-1))^p := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq.le _)
      exact (mul_le_mul_of_nonneg_left (one_add_barrierB11 hp) (coeff_pos hp).le).trans
        (mul_le_mul_of_nonneg_right ha h0.le)
    _ = _ := by ring


def restricted11 (p : ℝ) (N : ℕ) : Set ℝ :=
  {K | 0 ≤ K ∧ ∀ z, Cone p z → (∀ i ≥ N, z i = 0) → Bound p K (T z) z}

theorem approximation11 {p : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hn : 0 < N) :
    IsLeast (restricted11 p N) (sInf (restricted11 p N)) ∧
    0 ≤ bestPower p - max (M p ^ p) (sInf (restricted11 p N)) ∧
    bestPower p - max (M p ^ p) (sInf (restricted11 p N)) ≤
      Acoeff p * (1+barrierB p) * (p/(p-1))^p / (∑ i ∈ range N, 1 / (i+1 : ℝ)) := by
  have hb := (best_power_least hp hq).1
  have hm := sharp_lower9 hp hb
  have b : bestPower p ∈ restricted11 p N :=
    ⟨(Real.rpow_nonneg (show 0 ≤ M p from div_nonneg zero_le_one (by linarith)) p).trans hm,
      fun z hz _ => (comparison_iff (by linarith : 0 < p) (Bound p (bestPower p))).mp hb z hz⟩
  have bd : BddBelow (restricted11 p N) := ⟨0,fun _ h => h.1⟩
  have hc := csInf_mem_closure (show (restricted11 p N).Nonempty from ⟨_,b⟩) bd
  have hl : IsLeast (restricted11 p N) (sInf (restricted11 p N)) := by
    refine ⟨⟨le_csInf ⟨_,b⟩ (fun _ h => h.1),?_⟩,fun _ h => csInf_le bd h⟩
    intro z hz hf
    refine ⟨(b.2 z hz hf).1,?_⟩
    apply closure_minimal (t := {K : ℝ | (∑' i, |T z i| ^ p) ≤ K * ∑' i, |z i| ^ p})
      _ (isClosed_le continuous_const (continuous_id.mul continuous_const)) hc
    exact fun _ h => (h.2 z hz hf).2
  refine ⟨hl,sub_nonneg.mpr (max_le hm (hl.2 b)),finite_error11 hp hq N hn (le_max_left _ _) ?_⟩
  intro z hz hf
  obtain ⟨hs,hu⟩ := hl.1.2 z hz hf
  exact ⟨hs,hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem critical_strict11 (hb : bellmanValue critical 0 ≤ M critical ^ critical / Acoeff critical)
    {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) (ht : Tail x y)
    (hs : Summable (fun i => |y i| ^ critical)) :
    (∑' i, |C x i| ^ critical) < M critical ^ critical * (∑' i, |y i| ^ critical) := by
  have hp : 1 < critical := by linarith [critical_left]
  have hy : Cone critical y := ⟨tail_nonneg hx ht,(cone_direction hx ht).1,hs⟩
  have h0 : 0 < y 0 := by
    by_contra! h
    have e : y = 0 := funext fun i => le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h) (hy.1 i)
    apply hne
    rw [recover ht,e]
    funext i
    simp [inv]
  obtain ⟨z,hz,h1,e⟩ := cone_normalize (by linarith : 0 < critical) hy
  have a := power_scale h0.le hz.2.2
  have b := power_scale h0.le (boundary_full hp (by linarith [critical_right]) hz).1
  rw [(cone_direction hx ht).2,e]
  simp only [T_scale,b.tsum_eq,a.tsum_eq]
  linarith only [mul_lt_mul_of_pos_left (bellman_strict11 hp critical_right hb hz h1)
    (Real.rpow_pos_of_pos h0 critical)]
theorem logratio12 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) :
    Real.log ((3+1*r)/(3-1*r)) ≤ r * Real.log 2 := by
  have hd : 0 < 3-1*r := by linarith
  have he : (0:ℝ) < 6 := by linarith
  have hv : 1 ≤ (3+1*r)/(3-1*r) := (one_le_div hd).mpr (by linarith)
  let z := ((3+1*r)/(3-1*r)-1)/((3+1*r)/(3-1*r)+1)
  have hz : z = 2*r/(6) := by
    unfold z
    have ha (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        (a/b-1)/(a/b+1) = (a-b)/(a+b) := by
      rw [show a/b+1 = (a+b)/b by field_simp]
      field_simp
    rw [ha _ _ (by positivity) hd, show (3:ℝ)+1*r-(3-1*r) = 2*r by ring,
      show (3:ℝ)+1*r+(3-1*r) = 6 by ring]
  have h0 : 0 < z := by rw [hz]; positivity
  have h1 : z ≤ 1/3*r := by rw [hz, div_le_iff₀ he]; nlinarith
  have h2 : z^2 ≤ 1/36 := by nlinarith [show z ≤ 1/6 by linarith]
  have h3 : 2*z^3/(3*(1-z^2)) ≤ z/40 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h2 h0.le]
  apply le_trans (log_upper8 hv)
  change 2*z + 2*z^3/(3*(1-z^2)) ≤ _
  linarith [mul_lt_mul_of_pos_left small9_log_two hr]

theorem B12 {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 3/2) :
    barrierB p ≤ 2/3*(p-1) := by
  let r := p-1
  have hr : 0 < r := sub_pos.mpr hp
  have hr1 : r ≤ 1/2 := by unfold r; linarith
  have ht := logratio12 hr hr1
  have hd : 0 < 3-1*r := by linarith
  rw [Real.log_div (by positivity) hd.ne'] at ht
  have h : (2:ℝ)^(-p) ≤ (3-1*r)/(2*(3+1*r)) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by norm_num), Real.log_div hd.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    unfold r at *
    linarith
  have h2 : (2:ℝ)^(-p) < 1 := h.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  rw [le_div_iff₀ (by positivity)] at h
  unfold barrierB
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  unfold r at h
  linarith

theorem chord12 {r a b x y z : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z)
    (he : a*x+b*z=y) : a*x^r+b*z^r ≤ y^r := by
  have h (v : ℝ) (hv : 0 ≤ v) : (v/y)^r ≤ 1+r*(v/y-1) := by
    have g := rpow_one_add_le_one_add_mul_self
      (s := v/y-1) (by linarith [div_nonneg hv hy.le]) hr.le hr1
    rwa [show 1+(v/y-1) = v/y by ring] at g
  have g := add_le_add (mul_le_mul_of_nonneg_left (h x hx) ha)
    (mul_le_mul_of_nonneg_left (h z hz) hb)
  rw [Real.div_rpow hx hy.le,Real.div_rpow hz hy.le,← mul_div_assoc,← mul_div_assoc,← add_div] at g
  have e : a*(1+r*(x/y-1))+b*(1+r*(z/y-1)) = 1 := by
    calc
      _ = a+b+r*((a*x+b*z)/y-(a+b)) := by ring
      _ = 1 := by rw [he,hab,div_self hy.ne']; ring
  rw [e] at g
  exact (div_le_one (Real.rpow_pos_of_pos hy _)).mp g

def L12 (p k t : ℝ) := phiSlope p (p*t)/(1-t/k)^(p-1)

theorem Lform12 {p k t : ℝ} (hp : 1 < p) (hk : 2 ≤ k) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    L12 p k t = ((p-1)*((p*t)/(1-t/k))^(p-1)+
      (((p-p*t)/(p-1))/(1-t/k))^(p-1))/p := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < 1-t/k := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have h : 0 ≤ (p-p*t)/(p-1) := div_nonneg
    (sub_nonneg.mpr (mul_le_of_le_one_right hp0.le ht1)) (by linarith)
  rw [Real.div_rpow (mul_nonneg hp0.le ht) hd.le, Real.div_rpow h hd.le]
  unfold L12 phiSlope
  ring

theorem between12 {p k x y z w : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h1 : w < L12 p k x) (h2 : w ≤ L12 p k z) : w ≤ L12 p k y := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hr : 0 < p-1 := by linarith
  have h0 := hx.trans_lt hxy
  have dx : 0 < 1-x/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dy : 0 < 1-y/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dz : 0 < 1-z/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have hzx : 0 < z-x := by linarith
  let a := (z-y)/(z-x)*(1-x/k)/(1-y/k)
  let b := (y-x)/(z-x)*(1-z/k)/(1-y/k)
  have ha : 0 ≤ a := by unfold a; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) hzx.le) dx.le) dy.le
  have hb : 0 ≤ b := by unfold b; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) hzx.le) dz.le) dy.le
  have kx : 0 < k-x := by linarith
  have ky : 0 < k-y := by linarith
  have kz : 0 < k-z := by linarith
  have hab : a+b=1 := by unfold a b; field_simp; ring
  let X (t : ℝ) := p*t/(1-t/k)
  let Y (t : ℝ) := ((p-p*t)/(p-1))/(1-t/k)
  have i : a*X x + b*X z = X y := by unfold a b X; field_simp; ring
  have j : a*Y x + b*Y z = Y y := by unfold a b Y; field_simp; ring
  have f := chord12 (x := X x) (y := X y) (z := X z) hr (by linarith) ha hb hab (by unfold X; positivity)
    (by unfold X; positivity) (by unfold X; have : 0 < z := (by linarith); positivity) i
  have g := chord12 (x := Y x) (y := Y y) (z := Y z) hr (by linarith) ha hb hab
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dx.le)
    (div_pos (div_pos (by nlinarith) hr) dy)
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dz.le) j
  rw [Lform12 hp hk hx (by linarith),lt_div_iff₀ hp0] at h1
  rw [Lform12 hp hk (by linarith) hz,le_div_iff₀ hp0] at h2
  rw [Lform12 hp hk h0.le (by linarith),le_div_iff₀ hp0]
  unfold X at f
  unfold Y at g
  linarith only [mul_le_mul_of_nonneg_left f hr.le,g,mul_le_mul_of_nonneg_left h1.le ha,
    mul_le_mul_of_nonneg_left h2 hb,congrArg (fun u => u*(w*p)) hab]

theorem choose12 {F d : ℝ → ℝ} {z v : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hd : ∀ t, HasDerivAt F (d t) t) (h0 : F 0 ≤ F z) (h1 : d 1 < 0)
    (hs : ∀ x y, 0 ≤ x → x < y → y < z → 0 < d x → 0 ≤ d y)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, F t ≤ v)
    (he : ∃ t ∈ Set.Icc (0:ℝ) 1, v = F t) :
    ∃ t : ℝ, z ≤ t ∧ t ≤ 1 ∧ d t = 0 ∧ F t = v := by
  have aux : ∃ t, z ≤ t ∧ t ≤ 1 ∧ F t = v := by
    obtain ⟨t,ht,et⟩ := he
    by_cases ht' : z ≤ t
    · exact ⟨t,ht',ht.2,et.symm⟩
    refine ⟨z,le_rfl,hz1.le,le_antisymm (hv _ ⟨hz.le,hz1.le⟩) ?_⟩
    by_contra! h
    have htz := lt_of_not_ge ht'
    have htp : 0 < t := lt_of_le_of_ne ht.1 (by intro e; rw [← e] at et; linarith)
    have mvt (a b : ℝ) (hab : a < b) := exists_hasDerivAt_eq_slope F d hab
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
    obtain ⟨x,hx,ex⟩ := mvt 0 t htp
    obtain ⟨y,hy,ey⟩ := mvt t z htz
    have dx : 0 < d x := by rw [ex]; exact div_pos (by linarith) (by linarith)
    have dy : d y < 0 := by rw [ey]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    exact dy.not_ge (hs x y hx.1.le (hx.2.trans hy.1) hy.2 dx)
  obtain ⟨t,ht,ht1,et⟩ := aux
  have hu : t < 1 := by
    by_contra! h
    have e := le_antisymm ht1 h
    subst t
    apply h1.not_ge
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hd 1)).1
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x hx hx'
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr ((hv x ⟨le_of_lt hx',le_of_lt hx⟩).trans_eq et.symm))
      (sub_nonpos.mpr (le_of_lt hx))
  have hm : IsLocalMax F t := by
    filter_upwards [Ioo_mem_nhds (hz.trans_le ht) hu] with x hx
    exact (hv x ⟨hx.1.le,hx.2.le⟩).trans_eq et.symm
  exact ⟨t,ht,ht1,hm.hasDerivAt_eq_zero (hd t),et⟩
theorem ends12 {p k b : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k) (hb : k ≤ b)
    (hu : b ≤ k + 2/3*(p-1)) :
    b/k*(1-(1/p)/k)^(p-1) ≤ phiSlope p (p*(1/p)) ∧
    phiSlope p (p*1) < b/k*(1-1/k)^(p-1) := by
  have hr : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hbk : 1 ≤ b/k := (one_le_div hk0).mpr hb
  have hi : 1/p < 1 := (div_lt_one hp0).mpr hp
  constructor
  · have he : phiSlope p 1 = 1 := by
      unfold phiSlope
      rw [div_self hr.ne', Real.one_rpow]
      field_simp
      ring
    rw [mul_one_div_cancel hp0.ne', he]
    have h1 : 1/p ≤ k := by linarith
    have a := rpow_one_add_le_one_add_mul_self (s := -((1/p)/k))
      (by linarith [(div_le_one hk0).mpr h1]) hr.le (by linarith)
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at a
    have h2 : b/k ≤ 1+(p-1)*((1/p)/k) := by
      rw [← mul_div_assoc, div_le_iff₀ hk0, add_mul, div_mul_cancel₀ _ hk0.ne',one_mul]
      have hi2 : 2/3 ≤ 1/p := (le_div_iff₀ hp0).mpr (by linarith)
      linarith only [hu,mul_le_mul_of_nonneg_left hi2 hr.le]
    apply le_trans (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ b/k))
    have ht : 0 ≤ (p-1)*((1/p)/k) := by positivity
    linarith only [h2,mul_le_mul_of_nonneg_right hbk ht]
  · rw [mul_one]
    have ha : phiSlope p p ≤ p-1 := by
      unfold phiSlope
      rw [sub_self,zero_div,Real.zero_rpow hr.ne',add_zero,div_le_iff₀ hp0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hp.le (by linarith)) hr.le
    have hd : 1/2 ≤ 1-1/k := by linarith [(div_le_iff₀ hk0).mpr (by linarith : (1:ℝ) ≤ 1/2*k)]
    have hx : 1-1/k ≤ 1 := sub_le_self _ (by positivity)
    have he := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1-1/k) hx (by linarith : p-1 ≤ 1)
    rw [Real.rpow_one] at he
    exact lt_of_lt_of_le (by linarith : phiSlope p p < (1-1/k)^(p-1))
      (le_mul_of_one_le_left (by linarith) hbk)


theorem zero12 {p k b : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (hl : 1+barrierC p ≤ level p) (hb : k+barrierC p ≤ b)
    (hu : b ≤ k + 2/3*(p-1)) :
    Phi p (p*0)+b*(1-0/k)^p ≤ Phi p (p*(1/p))+b*(1-(1/p)/k)^p := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have h₀ : Phi p 0 = -level p := by
    have hs := phi_scalar hp zero_le_one (le_refl (0:ℝ)) hp0.le
    simp only [Real.one_rpow, mul_zero, zero_div, Real.zero_rpow hp0.ne', sub_zero,
      one_mul, mul_one, zero_sub] at hs
    unfold level
    rw [← neg_div, eq_div_iff (coeff_pos hp).ne', mul_comm]
    exact hs
  have h₁ : 2/3*(p-1) ≤ 2 * barrierC p := by
    unfold barrierC
    field_simp
    nlinarith
  have h₂ : 0 ≤ 1-1/(p*k) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [mul_zero,h₀,zero_div,sub_zero,Real.one_rpow,mul_one,mul_one_div,div_self hp0.ne',
    Phi_at_one8 hp,zero_add,show 1/p/k = 1/(p*k) by field_simp]
  exact le_trans (by linarith : -level p + b ≤ k-1+barrierC p)
    ((lower_barrier hp hk).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg h₂ _)))


theorem station12 {p : ℝ} (hp : 1 < p) (hq : p < 3/2) (hl : 1+barrierC p ≤ level p)
    (i : ℕ) : ∃ t : ℝ, 1/p ≤ t ∧ t ≤ 1 ∧
    phiSlope p (p*t) = bellmanValue p (i+1)/(i+2:ℝ)*(1-t/(i+2:ℝ))^(p-1) ∧
    Phi p (p*t)+bellmanValue p (i+1)*(1-t/(i+2:ℝ))^p = bellmanValue p i := by
  let k := (i:ℝ)+2
  let b := bellmanValue p (i+1)
  have hk : 2 ≤ k := by unfold k; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hq2 : p < 2 := by linarith
  have h := bellmanValue_bounds hp hq2 (i+1)
  rw [Nat.cast_succ] at h
  have hb : k+barrierC p ≤ b := by unfold k b; linarith [h.1]
  have hu : b ≤ k+2/3*(p-1) := by unfold k b; linarith [h.2,B12 hp hq.le]
  have hend := ends12 hp hq hk (by linarith [hb,(barrierC_bounds hp).1] : k ≤ b) hu
  let F (s : ℝ) := Phi p (p*s) + b*(1-s/k)^p
  let d (s : ℝ) := phiSlope p (p*s)*p + b*(-(1/k)*p*(1-s/k)^(p-1))
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hd (s : ℝ) : HasDerivAt F (d s) s := by
    have z := hasDerivAt_id' s
    have f := (Phi_deriv8 hp (p*s)).comp s (z.const_mul p)
    have g := ((z.div_const k).const_sub 1).rpow_const (p := p) (Or.inr hp.le)
    simpa only [mul_one,Function.comp_def,F,d] using! f.add (g.const_mul b)
  have eq (x : ℝ) : d x = p*(phiSlope p (p*x)-b/k*(1-x/k)^(p-1)) := by unfold d; ring
  have h1 : d 1 < 0 := by rw [eq]; exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr hend.2)
  have hz : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hs (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/p) (hdx : 0 < d x) :
      0 ≤ d y := by
    have hdpos (t : ℝ) (ht : t ≤ 1) : 0 < (1-t/k)^(p-1) :=
      Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))) _
    rw [eq] at hdx ⊢
    have hx' : b/k < L12 p k x := (lt_div_iff₀ (hdpos x (by linarith))).mpr
      (sub_pos.mp (pos_of_mul_pos_right hdx hp0.le))
    have hz' : b/k ≤ L12 p k (1/p) := (le_div_iff₀ (hdpos _ hz.le)).mpr hend.1
    exact mul_nonneg hp0.le (sub_nonneg.mpr ((le_div_iff₀ (hdpos y (by linarith))).mp
      (between12 hp hq hk hx hxy hy hz.le hx' hz')))
  obtain ⟨t,ht,ht1,e,g⟩ := choose12 (one_div_pos.mpr hp0) hz hd (zero12 hp hq hk hl hb hu)
    h1 hs ((bellmanValue_majorant hp hq2).2 i) (bellmanValue_attained hp hq2 i)
  rw [eq] at e
  exact ⟨t,ht,ht1,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hp0.ne'),g⟩
theorem powSlope12 {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Acoeff p * phiSlope p (p*t) = t^(p-1)+M p^p*(1-t)^(p-1) := by
  have h : 0 < p := by linarith
  have hr := sub_pos.mpr hp
  unfold Acoeff phiSlope M
  rw [Real.rpow_sub h, Real.rpow_two, show p-p*t = p*(1-t) by ring,
    Real.mul_rpow h.le ht, Real.div_rpow (mul_nonneg h.le (sub_nonneg.mpr ht1)) hr.le,
    Real.mul_rpow h.le (sub_nonneg.mpr ht1), Real.div_rpow zero_le_one hr.le, Real.one_rpow,
    Real.rpow_sub_one h.ne', Real.rpow_sub_one hr.ne']
  have a := Real.rpow_pos_of_pos h p
  have b := Real.rpow_pos_of_pos hr p
  field_simp

theorem adj_factor12 {p k : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k) :
    k ≤ (k+1)*((k-1)/k)^(p-1) := by
  have h0 : 0 < k := by linarith
  have h1 : 0 < (k-1)/k := div_pos (by linarith) h0
  have e := Real.rpow_le_rpow_of_exponent_ge h1 ((div_le_one h0).mpr (by linarith))
    (by linarith : p-1 ≤ 1/2)
  rw [← Real.sqrt_eq_rpow] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h1.le, ← mul_div_assoc, le_div_iff₀ h0]
  nlinarith

theorem adj_psi12 {p k s v : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (hs : 1/p ≤ s) (hsv : s < v) (hv : v ≤ 1) :
    (k+1)*v^(p-1)+k*M p^p*(1-v)^(p-1) < (k+1)*s^(p-1)+k*M p^p*(1-s)^(p-1) := by
  let f (x : ℝ) := (k+1)*x^(p-1)+k*M p^p*(1-x)^(p-1)
  let d (x : ℝ) := (k+1)*((p-1)*x^(p-1-1))+k*M p^p*(-1*(p-1)*(1-x)^(p-1-1))
  have hp0 : 0 < p := by linarith
  have hs0 : 1/2 < s := lt_of_lt_of_le (by rw [div_lt_div_iff₀ (by norm_num) hp0]; linarith) hs
  have hr := Real.continuous_rpow_const (sub_nonneg.mpr hp.le)
  have hc : Continuous f := (continuous_const.mul hr).add
    (continuous_const.mul (hr.comp (continuous_const.sub continuous_id)))
  have hd (x : ℝ) (hx : x ∈ Set.Ioo s v) : HasDerivAt f (d x) x := by
    have a := hasDerivAt_id' x
    have b := a.rpow_const (p := p-1) (Or.inl (by linarith [hx.1]))
    have c := (a.const_sub 1).rpow_const (p := p-1) (Or.inl (by linarith [hx.2]))
    simpa only [d,f,one_mul] using! (b.const_mul (k+1)).add (c.const_mul (k*M p^p))
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f d hsv hc.continuousOn hd
  have hx0 : 0 < 1-x := by linarith [hx.2]
  have h1 := Real.rpow_le_rpow_of_nonpos hx0 (by linarith [hx.1] : 1-x ≤ x)
    (by linarith : p-1-1 ≤ 0)
  have hm : 2 ≤ M p := (le_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have h2 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ M p by linarith) hp.le
  rw [Real.rpow_one] at h2
  have h3 : k+1 < k*M p^p := by nlinarith
  have h4 := mul_lt_mul_of_pos_right h3
    (mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos hx0 (p-1-1)))
  have h5 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (k+1)*(p-1) from mul_nonneg (by linarith) (by linarith))
  have h6 : d x < 0 := by unfold d; linarith only [h4,h5]
  rw [he, div_lt_iff₀ (sub_pos.mpr hsv), zero_mul] at h6
  exact sub_neg.mp h6

theorem adj12 {p k t s : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : 1/p ≤ s)
    (he : k*(t^(p-1)+M p^p*(1-t)^(p-1)) =
      ((k+1)*s^(p-1)+k*M p^p*(1-s)^(p-1)) * (1-t/k)^(p-1)) :
    (k-1)*t/(k-t) ≤ s := by
  let v := (k-1)*t/(k-t)
  have hk0 : 0 < k := by linarith
  have hd : 0 < k-t := by linarith
  have hv0 : 0 ≤ v := div_nonneg (mul_nonneg (by linarith) ht) hd.le
  have hv : v ≤ 1 := (div_le_one hd).mpr (by nlinarith)
  have hw : 0 < 1-t/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have ha : v*(1-t/k) = (k-1)/k*t := by unfold v; field_simp
  have hb : (1-v)*(1-t/k) = 1-t := by unfold v; field_simp; ring
  by_contra! h
  have a := mul_lt_mul_of_pos_right (adj_psi12 hp hq hk hs (show s < v from h) hv)
    (Real.rpow_pos_of_pos hw (p-1))
  rw [← he, add_mul, mul_assoc (k+1), mul_assoc (k*M p^p),
    ← Real.mul_rpow hv0 hw.le, ← Real.mul_rpow (sub_nonneg.mpr hv) hw.le, ha, hb,
    Real.mul_rpow (div_nonneg (by linarith) hk0.le) ht] at a
  linarith only [a, mul_le_mul_of_nonneg_right (adj_factor12 hp hq hk)
    (Real.rpow_nonneg ht (p-1))]

theorem adj_second12 {p k s b b' : ℝ} (hp : 1 < p) (hk : 2 ≤ k)
    (hs : 1/p ≤ s) (hs1 : s ≤ 1)
    (h2 : phiSlope p (p*s) = b'/(k+1)*(1-s/(k+1))^(p-1))
    (h3 : b = Phi p (p*s) + b'*(1-s/(k+1))^p) :
    Acoeff p*b = (k+1)*s^(p-1)+k*M p^p*(1-s)^(p-1) := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e := phi_scalar (s := 1) hp zero_le_one (mul_nonneg hp0.le hs0)
    (mul_le_of_le_one_right hp0.le hs1)
  rw [Real.one_rpow, one_mul,one_mul,one_mul,mul_div_cancel_left₀ _ hp0.ne'] at e
  have pe (x : ℝ) (hx : 0 ≤ x) : x^p = x^(p-1)*x := by
    rw [← Real.rpow_add_one' hx (by linarith : p-1+1 ≠ 0),sub_add_cancel]
  have eq : b'*(1-s/(k+1))^p = (k+1-s)*phiSlope p (p*s) := by
    rw [h2,pe _ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))]
    field_simp
  rw [h3, eq, mul_add, e, mul_left_comm (Acoeff p) (k+1-s), powSlope12 hp hs0 hs1,
      pe s hs0, pe (1-s) (by linarith)]
  ring

theorem adjacent12 {p k t s b b' : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : 1/p ≤ s) (hs1 : s ≤ 1)
    (h1 : phiSlope p (p*t) = b/k*(1-t/k)^(p-1))
    (h2 : phiSlope p (p*s) = b'/(k+1)*(1-s/(k+1))^(p-1))
    (h3 : b = Phi p (p*s) + b'*(1-s/(k+1))^p) : (k-1)*t/(k-t) ≤ s := by
  apply adj12 hp hq hk ht ht1 hs
  rw [← adj_second12 hp hk hs hs1 h2 h3, ← powSlope12 hp ht ht1,h1]
  have hk0 : 0 < k := by linarith
  field_simp

theorem prefix_tail12 {p : ℝ} (hp : 1 < p) (hq : p < 2) (c : ℕ → ℝ) (N : ℕ)
    (hs : ∀ t : ℝ, 1/p < t → t ≤ 1 → Controls (fun i => if i < N then c i else t)) :
    (∑ i ∈ range N, controlMean c i ^ p * Phi p (p*c i)) +
      controlMean c N ^ p * ((N:ℝ)+1+barrierC p) ≤ V p := by
  have a := slope_limit9 hp
  have h := (a.mul_const ((N:ℝ)+1+barrierC p)).const_mul (controlMean c N ^ p)
  rw [one_mul] at h
  apply le_of_tendsto (h.const_add (∑ i ∈ range N, controlMean c i ^ p * Phi p (p*c i)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    a.eventually (lt_mem_nhds zero_lt_one)] with u hu hv hf
  change 1 < u at hu
  change u < p at hv
  have hp0 : 0 < p := by linarith
  have e : p*(u/p) = u := mul_div_cancel₀ _ hp0.ne'
  have hg : 0 ≤ Phi p (p*(u/p)) := by
    rw [e]
    change 0 < Phi p u / (u-1) at hf
    rw [lt_div_iff₀ (sub_pos.mpr hu),zero_mul] at hf
    exact hf.le
  have hl := (div_lt_div_iff_of_pos_right hp0).mpr hu
  have hr := (div_le_one hp0).mpr hv.le
  let z := fun i => if i < N then c i else u/p
  have hz : Controls z := hs _ hl hr
  have b := tail9 hp hq hl hr hg hz (N := N) (fun i hi => if_neg (not_lt.mpr hi))
  have eq (i : ℕ) (hi : i ≤ N) : controlMean z i = controlMean c i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [controlMean,controlMean,ih (Nat.le_of_succ_le hi),
        show z i = c i from if_pos hi]
  have eq' : (∑ i ∈ range N, controlMean z i ^ p * Phi p (p*z i)) =
      ∑ i ∈ range N, controlMean c i ^ p * Phi p (p*c i) := by
    apply sum_congr rfl
    intro i hi
    rw [eq i (mem_range.mp hi).le, show z i = c i from if_pos (mem_range.mp hi)]
  rw [eq',eq N le_rfl,e] at b
  exact b

theorem prefix12 {p : ℝ} (hp : 1 < p) (hq : p < 2) {c : ℕ → ℝ} (hc : Controls c)
    (N : ℕ) (hs : ∀ t : ℝ, 1/p < t → t ≤ 1 → Controls (fun i => if i < N then c i else t))
    (he : ∀ i < N, Phi p (p*c i) + bellmanValue p (i+1) * (1-c i/(i+2:ℝ))^p = bellmanValue p i) :
    bellmanValue p 0 ≤ V p + controlMean c N ^ p * (barrierB p - barrierC p) := by
  let a := fun i => controlMean c i ^ p * bellmanValue p i
  have eq : (∑ i ∈ range N, controlMean c i ^ p * Phi p (p*c i)) = a 0 - a N := by
    rw [← sum_range_sub' a N]
    apply sum_congr rfl
    intro i hi
    have h0 : 0 ≤ 1-c i/(i+2 : ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < i+2)).mpr
        (by linarith [(hc.1 i).2, Nat.cast_nonneg (α := ℝ) i]))
    unfold a
    rw [controlMean,  Real.mul_rpow (controlMean_pos hc i).le h0,
      ← he i (mem_range.mp hi)]
    ring
  have d := prefix_tail12 hp hq c N hs
  rw [eq] at d
  unfold a at d
  rw [controlMean,Real.one_rpow,one_mul] at d
  linarith only [d,mul_le_mul_of_nonneg_left (bellmanValue_bounds hp hq N).2
    (Real.rpow_nonneg (controlMean_pos hc N).le p)]


theorem control_decay12 {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : Controls c)
    (hl : ∀ i, 1/p ≤ c i) :
    Tendsto (fun i => controlMean c i ^ p) atTop (𝓝 0) := by
  have ha (i : ℕ) : controlMean c i ^ p * ((i:ℝ)+2) ≤ 2 := by
    induction i with
    | zero => simp [controlMean]
    | succ i ih =>
      have h0 : 0 ≤ 1-c i/(i+2 : ℝ) :=
        sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < i+2)).mpr
          (by linarith [(hc.1 i).2, Nat.cast_nonneg (α := ℝ) i]))
      have hw := bellman_weight (by linarith : 0 < p)
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : (1:ℝ) < i+2) (hl i) (hc.1 i).2
      rw [controlMean, Real.mul_rpow (controlMean_pos hc i).le h0, Nat.cast_succ,
        show (i:ℝ)+1+2 = i+2+1 by ring,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (controlMean_pos hc i).le p)).trans ih
  have htop : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop := by
    exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop htop)
  · exact fun i => Real.rpow_nonneg (controlMean_pos hc i).le p
  · exact fun i => (le_div_iff₀ (by positivity : (0:ℝ) < i+2)).mpr (ha i)

theorem prefix_limit12 {p : ℝ} (hp : 1 < p) (hq : p < 2) {c : ℕ → ℝ} (hc : Controls c)
    (hl : ∀ i, 1/p ≤ c i)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1/p < t → t ≤ 1 →
      Controls (fun i => if i < N then c i else t))
    (he : ∀ i, Phi p (p*c i) + bellmanValue p (i+1) * (1-c i/(i+2:ℝ))^p = bellmanValue p i) :
    bellmanValue p 0 ≤ V p := by
  have h := ((control_decay12 hp hc hl).mul_const (barrierB p - barrierC p)).const_add (V p)
  rw [zero_mul, add_zero] at h
  exact ge_of_tendsto h (hs.mono fun N hn => prefix12 hp hq hc N hn (fun i _ => he i))


theorem scaled_slope12 {p k x y : ℝ} (hp : 1 < p) (hq : p < 3/2)
    (hk : 2 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (he : (k-1)*x + k*(p-1)*y = k*p) :
    ((p-1)*x^(p-1) + y^(p-1))/p ≤ 1 + (p-1)^2/(p*(k-1)) := by
  have hr : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hk1 : 0 < k-1 := by linarith
  have h (z : ℝ) (hz : 0 ≤ z) : z^(p-1) ≤ 1+(p-1)*(z-1) := by
    have a := rpow_one_add_le_one_add_mul_self (s := z-1) (by linarith) hr.le (by linarith)
    rwa [show 1+(z-1) = z by ring] at a
  have a := mul_le_mul_of_nonneg_left (h x hx) hr.le
  have d : 0 ≤ k-1-k*(p-1)^2 := by
    have hh : (p-1)^2 ≤ 1/2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ k)]
  have e : ((p-1)*(x-1)+y-1)*(k-1) ≤ p-1 := by
    linarith only [mul_nonneg d (sub_nonneg.mpr hy1), congrArg (fun z => (p-1)*z) he]
  have f := mul_le_mul_of_nonneg_left e hr.le
  have g := mul_le_mul_of_nonneg_left (add_le_add a (h y hy)) hk1.le
  field_simp
  linarith

theorem terminal12 {p k b t : ℝ} (hp : 1 < p) (hq : p < 3/2) (hk : 2 ≤ k)
    (hn : 2*(p-1)*k < k-1) (hb : k+barrierC p ≤ b) (ht : 1/p ≤ t) (ht1 : t ≤ 1)
    (he : phiSlope p (p*t) = b/k*(1-t/k)^(p-1)) : (k-1)*t/(k-t) < 1/p := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hr : 0 < p-1 := by linarith
  have ht0 := (one_div_pos.mpr hp0).trans_le ht
  have hkt : 0 < k-t := by linarith
  have hw : 0 < 1-t/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have hy : 0 ≤ (p-p*t)/(p-1) := div_nonneg (by nlinarith) hr.le
  by_contra! hn'
  rw [div_le_div_iff₀ hp0 (by linarith : 0 < k-t)] at hn'
  have hy1 : (p-p*t)/(p-1)/(1-t/k) ≤ 1 := by
    rw [div_le_one hw, div_le_iff₀ hr]
    field_simp
    linarith
  have e : (k-1)*(p*t/(1-t/k)) + k*(p-1)*((p-p*t)/(p-1)/(1-t/k)) = k*p := by
    field_simp
    ring
  have a := scaled_slope12 hp hq hk (div_nonneg (mul_nonneg hp0.le ht0.le) hw.le)
    (div_nonneg hy hw.le) hy1 e
  rw [Real.div_rpow (mul_nonneg hp0.le ht0.le) hw.le, Real.div_rpow hy hw.le,
    ← mul_div_assoc, ← add_div, div_right_comm] at a
  change phiSlope p (p*t) / (1-t/k)^(p-1) ≤ _ at a
  rw [he, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hw _).ne'] at a
  have hl : 1 + (p-1)^2/(p*(k-1)) < (k+barrierC p)/k := by
    unfold barrierC
    field_simp
    linarith only [mul_lt_mul_of_pos_left hn hr]
  exact (hl.trans_le (div_le_div_of_nonneg_right hb hk0.le)).not_ge a


theorem splice12 {p : ℝ} (hp : 1 < p) (hq : p < 3/2) {c : ℕ → ℝ} (hc : Controls c)
    (hl : ∀ i, 1/p ≤ c i)
    (he : ∀ i : ℕ, phiSlope p (p*c i) =
      bellmanValue p (i+1)/(i+2:ℝ)*(1-c i/(i+2:ℝ))^(p-1)) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, 1/p < t → t ≤ 1 →
      Controls (fun i => if i < N then c i else t) := by
  have hd : 0 < 1-2*(p-1) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1/(1-2*(p-1)))
  filter_upwards [eventually_ge_atTop m] with N hN
  intro t ht ht1
  have ht0 : 0 < t := (one_div_pos.mpr (by linarith : 0 < p)).trans ht
  constructor
  · intro i
    dsimp only
    split
    · exact hc.1 i
    · exact ⟨ht0.le,ht1⟩
  · intro i
    dsimp only
    by_cases h : i+1 < N
    · simp only [if_pos h, if_pos (Nat.lt_of_succ_lt h)]
      exact hc.2 i
    rw [if_neg h]
    by_cases l : i < N
    · rw [if_pos l]
      have hm' : 1/(1-2*(p-1)) < (i:ℝ)+2 := by
        have hmN : (m:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show m ≤ i+1 by omega)
        linarith
      rw [div_lt_iff₀ hd] at hm'
      have hb := (bellmanValue_bounds hp (by linarith : p < 2) (i+1)).1
      rw [Nat.cast_succ] at hb
      have ha := terminal12 hp hq (show 2 ≤ (i:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
        (by linarith) (show (i:ℝ)+2+barrierC p ≤ bellmanValue p (i+1) by linarith)
        (hl i) (hc.1 i).2 (he i)
      rw [show (i:ℝ)+2-1 = i+1 by ring] at ha
      exact (ha.trans ht).le
    · rw [if_neg l, div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) i] :
        0 < (i:ℝ)+2-t), mul_comm t]
      exact mul_le_mul_of_nonneg_right (by linarith) ht0.le

theorem bellman_eq_V12 {p : ℝ} (hp : 1 < p) (hq : p < 3/2)
    (hl : 1+barrierC p ≤ level p) : bellmanValue p 0 = V p := by
  have hq2 : p < 2 := by linarith
  choose c hc using station12 hp hq hl
  have hc0 (i : ℕ) : 1/p ≤ c i := (hc i).1
  have hc1 (i : ℕ) : c i ≤ 1 := (hc i).2.1
  have hpos (i : ℕ) : 0 ≤ c i := (div_nonneg zero_le_one (by linarith : 0 ≤ p)).trans (hc0 i)
  have he (i : ℕ) := (hc i).2.2.1
  have hb (i : ℕ) := (hc i).2.2.2
  have ha : Controls c := by
    refine ⟨fun i => ⟨hpos i,hc1 i⟩, ?_⟩
    intro i
    have h2 := he (i+1)
    have h3 := hb (i+1)
    rw [Nat.cast_succ,show (i:ℝ)+1+2 = (i:ℝ)+2+1 by ring] at h2 h3
    have a := adjacent12 hp hq (by linarith [Nat.cast_nonneg (α := ℝ) i] : 2 ≤ (i:ℝ)+2)
      (hpos i) (hc1 i) (hc0 (i+1)) (hc1 (i+1)) (he i) h2 h3.symm
    rwa [show (i:ℝ)+2-1 = (i:ℝ)+1 by ring] at a
  exact le_antisymm (prefix_limit12 hp hq2 ha hc0 (splice12 hp hq ha hc0 he) hb)
    (V_bellman hp hq2)

theorem bellman_critical12 : bellmanValue critical 0 ≤ level critical := by
  have hp : 1 < critical := by linarith [critical_left]
  have hq : critical < 2 := by linarith [critical_right]
  have hv := (original_threshold hp hq).mp critical_valid
  rw [bellman_eq_V12 hp critical_right ((V_lower9 hp hq).trans hv)]
  exact hv

theorem critical_original12 {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (ht : Tail x y) (hs : Summable (fun i => |y i| ^ critical)) :
    (∑' i, |C x i| ^ critical) < M critical ^ critical * (∑' i, |y i| ^ critical) :=
  critical_strict11 bellman_critical12 hx hne ht hs


def normP (p : ℝ) (x : ℕ → ℝ) := (∑' i, |x i| ^ p) ^ (p⁻¹ : ℝ)

theorem normP_eq12 {p : ℝ} (hp : 1 < p) (hq : p < 2) (x y : ℕ → ℝ) :
    normP p (C x) = bestConstant p * normP p y ↔
    (∑' i, |C x i| ^ p) = bestConstant p ^ p * (∑' i, |y i| ^ p) := by
  have h0 : 0 < p := by linarith
  have hy : 0 ≤ ∑' i, |y i| ^ p := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hx : 0 ≤ ∑' i, |C x i| ^ p := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hb := (bestConstant_spec hp hq).1.le
  unfold normP
  constructor
  · intro h
    have g := congrArg (fun a : ℝ => a ^ p) h
    rwa [Real.mul_rpow hb (Real.rpow_nonneg hy _), Real.rpow_inv_rpow hx h0.ne',
      Real.rpow_inv_rpow hy h0.ne'] at g
  · intro h
    rw [h, Real.mul_rpow (Real.rpow_nonneg hb _) hy, Real.rpow_rpow_inv hb h0.ne']

def Attains (p : ℝ) := ∃ x y, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ Tail x y ∧
    Summable (fun i => |y i| ^ p) ∧ Summable (fun i => |C x i| ^ p) ∧
    normP p (C x) = bestConstant p * normP p y

theorem attainment_iff12 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    Attains p ↔ critical < p := by
  constructor
  · rintro ⟨x,y,hx,hn,ht,hs,_,he⟩
    by_contra! h
    have g := (normP_eq12 hp hq x y).mp he
    rw [(theoremA_first.2.2 p hp hq).1.mpr h] at g
    rcases h.eq_or_lt with e|l
    · subst p
      exact (critical_original12 hx hn ht hs).ne g
    · exact (subcritical_original hp l hx hn ht hs).ne g
  · intro h
    obtain ⟨x,y,hx,hn,ht,hs,hy,hu,he⟩ := attainment_original10 h hq
    exact ⟨x,y,hx,hn,ht,hs,hu,(normP_eq12 hp hq x y).mpr (by rw [hy,mul_one,he])⟩

theorem theoremA : ∃! r : ℝ, r ∈ Set.Ioo (13/10:ℝ) (3/2) ∧
    ∀ p : ℝ, 1 < p → p < 2 →
      (bestConstant p = M p ↔ p ≤ r) ∧ (M p < bestConstant p ↔ r < p) ∧
      (Attains p ↔ r < p) := by
  refine ⟨critical,⟨⟨critical_left,critical_right⟩,fun p hp hq =>
    ⟨(theoremA_first.2.2 p hp hq).1,(theoremA_first.2.2 p hp hq).2,attainment_iff12 hp hq⟩⟩,?_⟩
  rintro r ⟨hr,h⟩
  exact unique_phase_boundary.unique ⟨hr,fun p hp hq =>
    ⟨(h p hp hq).1,(h p hp hq).2.1⟩⟩ ⟨⟨critical_left,critical_right⟩,theoremA_first.2.2⟩
def Z13 (p : ℝ) (m : ℕ) := ∑' i : ℕ, 1 / ((i:ℝ)+m)^p

theorem summable13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {m : ℕ} (hm : 0 < m) :
    Summable (fun i : ℕ => 1 / ((i:ℝ)+m)^p) := by
  have hp0 : 0 < p := by linarith
  have hs := (boundary_full hp hq (spike_cone hp0)).1
  rw [spike_output] at hs
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hs
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ hp0.le
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem zeta_block13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)^(2-p:ℝ) / (2:ℝ)^p ≤ (N:ℝ) * Z13 p N := by
  have h : 0 < (N:ℝ) := by positivity
  have he : (N:ℝ)^(2-p:ℝ) / (2:ℝ)^p =
      (N:ℝ) * ∑ _i ∈ range N, (1:ℝ)/(2*(N:ℝ))^p := by
    rw [Real.rpow_sub h, Real.rpow_two, Real.mul_rpow (by norm_num) h.le,
      sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [he]
  apply mul_le_mul_of_nonneg_left _ h.le
  refine le_trans (sum_le_sum ?_)
    ((summable13 hp hq hN).sum_le_tsum (range N) (fun i _ => by positivity))
  intro i hi
  have hi' : (i:ℝ) < N := by exact_mod_cast mem_range.mp hi
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))

theorem large13 {p : ℝ} (hp : 1 < p) (hq : p < 2) (m : ℕ) :
    ∃ N : ℕ, m < N ∧ (m:ℝ)*Z13 p m < (N:ℝ)*Z13 p N := by
  let a := (m:ℝ)*Z13 p m*(2:ℝ)^p
  have ha : 0 ≤ a := by
    have h : 0 ≤ Z13 p m := tsum_nonneg (fun i => by positivity)
    unfold a
    positivity
  have h : 0 < 2-p := by linarith
  obtain ⟨N,hm,hn⟩ := (show ∃ N : ℕ, (m:ℝ) < N ∧ a^((2-p)⁻¹) < (N:ℝ) from by
    obtain ⟨N,hN⟩ := exists_nat_gt (max (m:ℝ) (a^((2-p)⁻¹)))
    exact ⟨N,max_lt_iff.mp hN⟩)
  have hm' : m < N := by exact_mod_cast hm
  refine ⟨N,hm',lt_of_lt_of_le ?_ (zeta_block13 hp hq (Nat.zero_le m |>.trans_lt hm'))⟩
  rw [lt_div_iff₀ (by positivity)]
  have hd := Real.rpow_lt_rpow (Real.rpow_nonneg ha _) hn h
  rw [Real.rpow_inv_rpow ha h.ne'] at hd
  exact hd


def mask13 (p : ℝ) (m i : ℕ) := if i < m-1 then (0:ℝ) else 1/(i+1:ℝ)^p

theorem mask_sum13 {p : ℝ} {m : ℕ} (hm : 0 < m)
    (hs : Summable (fun i : ℕ => 1 / ((i:ℝ)+m)^p)) :
    HasSum (mask13 p m) (Z13 p m) := by
  apply (hasSum_nat_add_iff' (m-1)).mp
  rw [show ∑ i ∈ range (m-1), mask13 p m i = 0 from
    sum_eq_zero fun i hi => if_pos (mem_range.mp hi), sub_zero]
  have e : (fun i => mask13 p m (i+(m-1))) = (fun i : ℕ => 1 / ((i:ℝ)+m)^p) := by
    funext i
    rw [mask13,if_neg (by omega), Nat.cast_add,Nat.cast_sub hm,Nat.cast_one]
    ring_nf
  rw [e]
  exact hs.hasSum

theorem mask_le13 {p : ℝ} {m N : ℕ} (hn : m < N) (i : ℕ) :
    mask13 p N i ≤ mask13 p m i := by
  unfold mask13
  split_ifs <;> first | exact le_rfl | omega | positivity

theorem mass_change13 {p a b S : ℝ} {m N : ℕ} (hn : m < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ S)
    (hM : HasSum (mask13 p m) (Z13 p m)) (hN : HasSum (mask13 p N) (Z13 p N))
    {u v : ℕ → ℝ} (hu : Summable (fun i => |u i|^p))
    (he : ∀ i < m-1, v i = u i)
    (h0 : ∀ i ≥ m-1, u i = S/(i+1:ℝ))
    (h1 : ∀ i ≥ m-1, v i = (if i < N-1 then a else b)/(i+1:ℝ)) :
    (∑' i, |v i|^p) = (∑' i, |u i|^p) + (a^p-S^p)*Z13 p m + (b^p-a^p)*Z13 p N := by
  have g := (hu.hasSum.add (hM.mul_left (a^p-S^p))).add (hN.mul_left (b^p-a^p))
  refine HasSum.tsum_eq ?_
  apply g.congr_fun
  intro i
  by_cases hi : i < m-1
  · simp [he i hi,mask13,hi,show i < N-1 by omega]
  rw [h0 i (by omega),h1 i (by omega),abs_of_nonneg (div_nonneg hs (by positivity)),
    Real.div_rpow hs (by positivity)]
  unfold mask13
  rw [if_neg hi]
  split_ifs <;> rw [abs_of_nonneg (div_nonneg (by assumption) (by positivity)),
    Real.div_rpow (by assumption) (by positivity)] <;> ring

def block13 (y : ℕ → ℝ) (m N : ℕ) (e : ℝ) (i : ℕ) :=
  if i < m then y i else if i < N then e else 0

theorem block_cone13 {p e : ℝ} {y : ℕ → ℝ} {m : ℕ} (hp : 1 < p) (hy : Cone p y)
    (he : 0 ≤ e) (hu : e ≤ y (m-1)) (N : ℕ) : Cone p (block13 y m N e) := by
  have hb (i : ℕ) : 0 ≤ block13 y m N e i := by
    unfold block13
    split
    · exact hy.1 _
    · split <;> first | exact he | exact le_rfl
  refine ⟨hb, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j < m
    · simpa only [block13, if_pos hj, if_pos (hij.trans_lt hj)] using hy.2.1 hij
    by_cases hjN : j < N
    · rw [block13, if_neg hj, if_pos hjN, block13]
      split
      · exact hu.trans (hy.2.1 (by omega))
      · rw [if_pos (hij.trans_lt hjN)]
    · rw [block13, if_neg hj, if_neg hjN]
      exact hb i
  · apply summable_of_ne_finset_zero (s := range (m+N))
    intro i hi
    rw [mem_range] at hi
    rw [block13, if_neg (by omega : ¬ i < m), if_neg (by omega : ¬ i < N),
      abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]

theorem block_sum13 {m N : ℕ} (hn : m ≤ N) (e : ℝ) (y : ℕ → ℝ) :
    (∑ i ∈ range N, block13 y m N e i) = (∑ i ∈ range m, y i) + ((N:ℝ)-m)*e := by
  have a := sum_range_add (block13 y m N e) m (N-m)
  rw [Nat.add_sub_of_le hn] at a
  rw [a, sum_congr (s₁ := range m) (f := block13 y m N e) (g := y) rfl
    (fun i hi => if_pos (mem_range.mp hi)),
    sum_congr (s₁ := range (N-m)) (f := fun i => block13 y m N e (m+i)) (g := fun _ => e) rfl (fun i hi => by
      rw [mem_range] at hi
      rw [block13, if_neg (by omega : ¬ m+i < m), if_pos (by omega : m+i < N)])]
  simp [Nat.cast_sub hn]

theorem block_mass13 {p e : ℝ} {y : ℕ → ℝ} {m N : ℕ}
    (hp : 1 < p) (hn : m < N) (hf : ∀ i ≥ m, y i = 0) (he : 0 ≤ e) :
    (∑' i, |block13 y m N e i|^p) = (∑' i, |y i|^p) + ((N:ℝ)-m)*e^p := by
  have hp0 : p ≠ 0 := by linarith
  rw [tsum_eq_sum (s := range N) (fun i hi => by
    rw [mem_range] at hi
    rw [block13, if_neg (by omega : ¬ i < m), if_neg hi, abs_zero, Real.zero_rpow hp0]),
    tsum_eq_sum (s := range m) (fun i hi => by
      rw [mem_range] at hi
      rw [hf i (by omega), abs_zero, Real.zero_rpow hp0]),
    ← block_sum13 hn.le (e^p) (fun i => |y i|^p)]
  apply sum_congr rfl
  intro i hi
  by_cases h : i < m
  · simp only [block13, if_pos h]
  · simp only [block13, if_neg h, if_pos (mem_range.mp hi), abs_of_nonneg he]

theorem block_head13 {m i : ℕ} (hi : i < m-1) (N : ℕ) (e : ℝ) (y : ℕ → ℝ) :
    T (block13 y m N e) i = T y i := by
  have a : (∑ j ∈ range (i+1), block13 y m N e j) = ∑ j ∈ range (i+1), y j := by
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    exact if_pos (by omega : j < m)
  unfold T C
  rw [a, block13, if_pos (by omega : i+1 < m)]

theorem block_tail13 {m N i : ℕ} (hn : m < N) (hi : m-1 ≤ i) (e : ℝ) (y : ℕ → ℝ) :
    T (block13 y m N e) i = ((∑ j ∈ range m, y j) - (m:ℝ)*e +
      if i < N-1 then 0 else (N:ℝ)*e)/(i+1:ℝ) := by
  unfold T C
  have hm : m ≤ i+1 := by omega
  by_cases h : i < N-1
  · have a : (∑ j ∈ range (i+1), block13 y m N e j) =
        ∑ j ∈ range (i+1), block13 y m (i+1) e j := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp only [block13, if_pos hj, if_pos (by omega : j < N)]
    rw [a, block_sum13 hm, Nat.cast_succ, block13, if_neg (not_lt.mpr hm),
      if_pos (by omega : i+1 < N), if_pos h]
    field_simp
    ring
  · have a : (∑ j ∈ range (i+1), block13 y m N e j) =
        ∑ j ∈ range N, block13 y m N e j := by
      symm
      apply sum_subset (range_mono (by omega : N ≤ i+1))
      intro j _ hj
      rw [mem_range] at hj
      rw [block13, if_neg (by omega : ¬ j < m), if_neg hj]
    rw [a, block_sum13 hn.le, block13, if_neg (not_lt.mpr hm),
      if_neg (by omega : ¬ i+1 < N), if_neg h]
    ring

theorem gain13 {p m N S K A B u : ℝ} (hp : 1 < p) (hm : 0 < m) (hn : m < N)
    (hs : 0 < S) (hu : 0 < u) (ha : B ≤ A) (hb : 0 ≤ B) (hg : m*A < N*B) :
    ∃ e : ℝ, 0 < e ∧ e ≤ u ∧ 0 < S-m*e ∧
      S^p*A + K*((N-m)*e^p) < (S-m*e)^p*(A-B) + (S-m*e+N*e)^p*B := by
  have hr : 0 < p-1 := by linarith
  have hd := ((Real.continuous_rpow_const hr.le).continuousAt (x := (0:ℝ))).tendsto.const_mul
    (K*(N-m))
  rw [Real.zero_rpow hr.ne',mul_zero] at hd
  have hpos : 0 < p*S^(p-1)*(N*B-m*A) :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hs _)) (sub_pos.mpr hg)
  have hlim := (hd.eventually (gt_mem_nhds hpos)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hlim' : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e ∧ e < u ∧ e < S/m := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hs hm))] with e he he' he''
    exact ⟨he,he',he''⟩
  obtain ⟨e,he,he0,heu,hes⟩ := (hlim.and hlim').exists
  change K*(N-m)*e^(p-1) < p*S^(p-1)*(N*B-m*A) at he
  have he1 : 0 < S-m*e := by linarith [(lt_div_iff₀ hm).mp hes]
  have he2 : 0 < S-m*e+N*e := add_pos he1 (mul_pos (hm.trans hn) he0)
  refine ⟨e,he0,heu.le,he1,?_⟩
  have h1 := mul_le_mul_of_nonneg_right (tangent11 hp hs.le he1.le) (sub_nonneg.mpr ha)
  have h2 := mul_le_mul_of_nonneg_right (tangent11 hp hs.le he2.le) hb
  have h3 := mul_lt_mul_of_pos_right he he0
  rw [mul_assoc (K*(N-m)), ← Real.rpow_add_one he0.ne', sub_add_cancel] at h3
  linarith only [h1,h2,h3]


theorem improve13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y)
    {m : ℕ} (hm : 0 < m) (hl : 0 < y (m-1)) (hf : ∀ i ≥ m, y i = 0) (K : ℝ) :
    ∃ z, Cone p z ∧ (∃ N, ∀ i ≥ N, z i = 0) ∧
    (∑' i, |T y i|^p) - K*(∑' i, |y i|^p) < (∑' i, |T z i|^p) - K*(∑' i, |z i|^p) := by
  let S := ∑ i ∈ range m, y i
  have hs : 0 < S := sum_pos' (fun i _ => hy.1 i) ⟨m-1,mem_range.mpr (by omega),hl⟩
  obtain ⟨N,hn,hg⟩ := large13 hp hq m
  have hM := mask_sum13 hm (summable13 hp hq hm)
  have hN := mask_sum13 (hm.trans hn) (summable13 hp hq (hm.trans hn))
  have ha : Z13 p N ≤ Z13 p m := hasSum_le (mask_le13 hn) hN hM
  have hb : 0 ≤ Z13 p N := tsum_nonneg fun _ => by positivity
  obtain ⟨e,he,hu,hd,hg'⟩ := gain13 (K := K) hp (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast hn : (m:ℝ) < N) hs hl ha hb hg
  refine ⟨block13 y m N e,block_cone13 hp hy he.le hu N,
    ⟨N,fun i hi => by simp [block13,not_lt.mpr hi,not_lt.mpr (hn.le.trans hi)]⟩,?_⟩
  have h0 (i : ℕ) (hi : m-1 ≤ i) : T y i = S/(i+1:ℝ) := by
    have eq : block13 y m N 0 = y := by
      funext j
      by_cases hj : j < m
      · simp [block13,hj]
      simp [block13,hj,hf j (by omega)]
    simpa [eq,S] using block_tail13 hn hi 0 y
  have h1 (i : ℕ) (hi : m-1 ≤ i) : T (block13 y m N e) i =
      (if i < N-1 then S-m*e else S-m*e+N*e)/(i+1:ℝ) := by
    rw [block_tail13 hn hi]
    unfold S
    split <;> simp
  rw [mass_change13 hn hd.le (add_nonneg hd.le (by positivity)) hs.le hM hN
    (boundary_full hp hq hy).1 (fun _ hi => block_head13 hi N e y) h0 h1,
    block_mass13 hp hn hf he.le]
  linarith only [hg']

theorem finite_strict13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y)
    (hne : y ≠ 0) (hf : ∃ N, ∀ i ≥ N, y i = 0) :
    (∑' i, |T y i|^p) < bestPower p * (∑' i, |y i|^p) := by
  classical
  let m := Nat.find hf
  have h : ∀ i ≥ m, y i = 0 := Nat.find_spec hf
  have hm : 0 < m := by
    by_contra! he
    exact hne (funext fun i => h i (by omega))
  have hl : 0 < y (m-1) := by
    by_contra! ha
    have he : ∀ i ≥ m-1, y i = 0 := fun i hi =>
      le_antisymm ((hy.2.1 hi).trans ha) (hy.1 i)
    exact Nat.find_min hf (show m-1 < m by omega) he
  obtain ⟨z,hz,_,hg⟩ := improve13 hp hq hy hm hl h (bestPower p)
  have b := ((comparison_iff (by linarith : 0 < p) (Bound p (bestPower p))).mp
    (best_power_least hp hq).1 z hz).2
  linarith

theorem strict_zeta13 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    zetaSeries p ^ (1/p : ℝ) < bestConstant p := by
  have hp0 : 0 < p := by linarith
  have h := finite_strict13 hp hq (spike_cone hp0)
    (fun h => by have g := congrFun h 0; simp [spike] at g)
    ⟨1,fun i hi => if_neg (by omega)⟩
  rw [spike_output,(spike_mass hp0).tsum_eq,mul_one] at h
  rw [one_div,bestConstant]
  exact Real.rpow_lt_rpow (show 0 ≤ zetaSeries p from tsum_nonneg fun _ => by positivity)
    h (by positivity)

theorem mass13 {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} {N : ℕ} (hf : ∀ i ≥ N, y i = 0) :
    (∑' i, |y i|^p) = ∑ i ∈ range N, |y i|^p := by
  apply tsum_eq_sum
  intro i hi
  rw [mem_range] at hi
  rw [hf i (by omega), abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]

theorem formula13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y)
    {N : ℕ} (hn : 0 < N) (hf : ∀ i ≥ N, y i = 0) :
    (∑' i, |T y i|^p) = (∑ i ∈ range (N-1), |T y i|^p) + (∑ i ∈ range N, y i)^p * Z13 p N := by
  let S := ∑ i ∈ range N, y i
  have hs : 0 ≤ S := sum_nonneg (fun i _ => hy.1 i)
  have he (i : ℕ) : |T y (i+(N-1))|^p = S^p * (1/((i:ℝ)+N)^p) := by
    have ha : N ≤ i+(N-1)+1 := by omega
    have hb : (∑ j ∈ range (i+(N-1)+1), y j) = S := by
      symm
      exact sum_subset (range_mono ha) fun j _ hj => hf j (le_of_not_gt fun h => hj (mem_range.mpr h))
    rw [T,C,hb,hf _ ha,sub_zero, abs_of_nonneg (div_nonneg hs (by positivity)),
      Real.div_rpow hs (by positivity), Nat.cast_add, Nat.cast_sub hn, Nat.cast_one,
      show (i:ℝ)+((N:ℝ)-1)+1 = i+N by ring]
    ring
  rw [← (boundary_full hp hq hy).1.sum_add_tsum_nat_add (N-1)]
  simp_rw [he]
  rw [tsum_mul_left]
  rfl

theorem near_max13 {p K : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hN : 0 < N) (hk : K < sInf (restricted11 p N)) :
    ∃ u : ℕ → ℝ, Cone p u ∧ (∑' i, |u i| ^ p) = 1 ∧
      (∀ i ≥ N, u i = 0) ∧ K < (∑' i, |T u i| ^ p) ∧ (∑' i, |T u i| ^ p) ≤ sInf (restricted11 p N) := by
  have hp0 : 0 < p := by linarith
  have hbest := (approximation11 hp hq N hN).1
  have hh : ∃ y, Cone p y ∧ (∀ i ≥ N, y i = 0) ∧ K * (∑' i, |y i| ^ p) < (∑' i, |T y i| ^ p) := by
    by_contra! h
    apply hk.not_ge
    apply hbest.2
    constructor
    · have hs : ∀ i ≥ N, spike i = 0 := fun i hi => if_neg (ne_of_gt (hN.trans_le hi))
      have a := h spike (spike_cone hp0) hs
      rw [(spike_mass hp0).tsum_eq, mul_one] at a
      exact (tsum_nonneg (fun i => Real.rpow_nonneg (abs_nonneg (T spike i)) p)).trans a
    · exact fun y hy hf => ⟨(boundary_full hp hq hy).1,h y hy hf⟩
  obtain ⟨y,hy,hf,hlt⟩ := hh
  have h0 : 0 < y 0 := by
    by_contra! h
    have he (i : ℕ) : y i = 0 :=
      le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h) (hy.1 i)
    have ht (i : ℕ) : T y i = 0 := by simp [T,C,he]
    simp [ht,he,Real.zero_rpow hp0.ne'] at hlt
  let S := ∑' i, |y i| ^ p
  have hs : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr h0.ne') p)
    (hy.2.2.le_tsum 0 (fun i _ => Real.rpow_nonneg (abs_nonneg _) _))
  let c := (S⁻¹) ^ (p⁻¹ : ℝ)
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hs) _
  have ec : c ^ p = S⁻¹ := Real.rpow_inv_rpow (inv_pos.mpr hs).le hp0.ne'
  let u := fun i => c * y i
  have hu : Cone p u := cone_scale hc.le hy
  have hn : (∑' i, |u i| ^ p) = 1 := by
    exact (power_scale hc.le hy.2.2).tsum_eq.trans
      (show c ^ p * S = 1 by rw [ec, inv_mul_cancel₀ hs.ne'])
  have hsupp (i : ℕ) (hi : N ≤ i) : u i = 0 := by simp [u,hf i hi]
  refine ⟨u,hu,hn,hsupp,?_,?_⟩
  · have ht := (power_scale hc.le (boundary_full hp hq hy).1).tsum_eq
    simp_rw [← T_scale] at ht
    rw [show (∑' i, |T u i| ^ p) = c ^ p * ∑' i, |T y i| ^ p from ht, ec,
      inv_mul_eq_div, lt_div_iff₀ hs]
    exact hlt
  · have b := (hbest.1.2 u hu hsupp).2
    rwa [hn, mul_one] at b

theorem exists_max13 {p : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ → ℕ → ℝ, (∀ j, Cone p (u j)) ∧ (∀ j, (∑' i, |u j i| ^ p) = 1) ∧
      (∀ j i, N ≤ i → u j i = 0) ∧ Tendsto (fun j => ∑' i, |T (u j) i| ^ p) atTop (𝓝 (sInf (restricted11 p N))) := by
  obtain ⟨v,_,hv,hl⟩ := exists_seq_strictMono_tendsto (sInf (restricted11 p N))
  choose u hu hn hf ha hb using fun j => near_max13 hp hq N hN (hv j)
  exact ⟨u,hu,hn,hf,tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun j => (ha j).le) hb⟩



theorem finite_attainment13 {p : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hn : 0 < N) :
    ∃ y, Cone p y ∧ (∀ i ≥ N, y i = 0) ∧ (∑' i, |y i|^p) = 1 ∧
      (∑' i, |T y i|^p) = sInf (restricted11 p N) := by
  obtain ⟨u,hu,hm,hs,ht⟩ := exists_max13 hp hq N hn
  obtain ⟨y,f,hf,hy,hc,_⟩ := subsequence10 hp u hu hm
  have hfin (i : ℕ) (hi : N ≤ i) : y i = 0 := by
    have g := hy i
    simp only [hs _ i hi] at g
    exact tendsto_nhds_unique g tendsto_const_nhds
  have hn1 : (∑' i, |y i|^p) = 1 := by
    have hr := Real.continuous_rpow_const (q := p) (by linarith)
    have a (i : ℕ) : Tendsto (fun j => |u (f j) i|^p) atTop (𝓝 (|y i|^p)) :=
      hr.continuousAt.tendsto.comp (hy i).abs
    rw [mass13 hp hfin]
    apply tendsto_nhds_unique (tendsto_finsetSum (range N) (fun i _ => a i))
    have e (j : ℕ) : (∑ i ∈ range N, |u (f j) i|^p) = 1 := by
      rw [← mass13 hp (hs (f j)),hm]
    simp only [e]
    exact tendsto_const_nhds
  refine ⟨y,hc,hfin,hn1,?_⟩
  have bound (n : ℕ) : sInf (restricted11 p N) - M p ^ p ≤ pot10 p y n := by
    apply le_of_tendsto_of_tendsto ((ht.comp hf.tendsto_atTop).sub_const (M p ^ p))
      (pot_cont10 hp (u := fun j => u (f j)) hy n)
    apply Eventually.of_forall
    intro j
    have a := pot_limit10 hp hq (hu (f j))
    rw [hm, mul_one] at a
    exact le_of_tendsto a ((eventually_ge_atTop n).mono fun i hi =>
      pot_mono10 hp hq (hu (f j)) hi)
  have g := ge_of_tendsto (pot_limit10 hp hq hc) (Eventually.of_forall bound)
  have b := ((approximation11 hp hq N hn).1.1.2 y hc hfin).2
  rw [hn1,mul_one] at b g
  linarith

theorem restricted_strict13 {p : ℝ} (hp : 1 < p) (hq : p < 2) (N : ℕ) (hn : 0 < N) :
    sInf (restricted11 p N) < bestPower p := by
  obtain ⟨y,hy,hf,hm,ht⟩ := finite_attainment13 hp hq N hn
  have hne : y ≠ 0 := by
    intro e
    simp [e,Real.zero_rpow (by linarith : p ≠ 0)] at hm
  have g := finite_strict13 hp hq hy hne ⟨N,hf⟩
  rwa [hm,mul_one,ht] at g

theorem restricted_mono13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {m N : ℕ}
    (hm : 0 < m) (hn : m ≤ N) :
    sInf (restricted11 p m) ≤ sInf (restricted11 p N) := by
  have b := (approximation11 hp hq N (hm.trans_le hn)).1.1
  exact (approximation11 hp hq m hm).1.2 ⟨b.1,fun z hz hf =>
    b.2 z hz (fun i hi => hf i (hn.trans hi))⟩

theorem restricted_limit13 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    Tendsto (fun N => sInf (restricted11 p N)) atTop (𝓝 (bestPower p)) := by
  have h0 : 0 < p := by linarith
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have h : ∃ m : ℕ, 0 < m ∧ a < sInf (restricted11 p m) := by
      by_contra! hh
      have ha0 := ((approximation11 hp hq 1 (by decide)).1.1.1).trans (hh 1 (by decide))
      apply ha.not_ge
      apply (best_power_least hp hq).2
      apply (comparison_iff h0 (Bound p a)).mpr
      apply finite_test h0 ha0
      rintro y hy ⟨N,hf⟩
      obtain ⟨hs,b⟩ := (approximation11 hp hq (N+1) (by omega)).1.1.2 y hy
        (fun i hi => hf i (by omega))
      exact ⟨hs,b.trans (mul_le_mul_of_nonneg_right (hh _ (by omega))
        (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _))⟩
    obtain ⟨m,hm,hl⟩ := h
    exact (eventually_ge_atTop m).mono fun i hi => hl.trans_le (restricted_mono13 hp hq hm hi)
  · intro b hb
    exact (eventually_gt_atTop 0).mono fun i hi => (restricted_strict13 hp hq i hi).trans hb

theorem quotient_gain13 {p : ℝ} (hp : 1 < p) (hq : p < 2) {y : ℕ → ℝ} (hy : Cone p y)
    (hne : y ≠ 0) (hf : ∃ N, ∀ i ≥ N, y i = 0) :
    ∃ z, Cone p z ∧ z ≠ 0 ∧ (∃ N, ∀ i ≥ N, z i = 0) ∧
    normP p (T y) / normP p y < normP p (T z) / normP p z := by
  have hp0 : 0 < p := by linarith
  have h0 : 0 < y 0 := by
    by_contra! h
    exact hne (funext fun i => le_antisymm ((hy.2.1 (Nat.zero_le i)).trans h) (hy.1 i))
  have hm : 0 < ∑' i, |y i|^p := lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr h0.ne') p)
    (hy.2.2.le_tsum 0 fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have h := (div_lt_iff₀ hm).mpr (finite_strict13 hp hq hy hne hf)
  obtain ⟨N,hN,hg⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((restricted_limit13 hp hq).eventually (lt_mem_nhds h))).exists
  obtain ⟨z,hz,hf',hm',ht⟩ := finite_attainment13 hp hq N hN
  have hn : z ≠ 0 := by
    intro e
    simp [e,Real.zero_rpow hp0.ne'] at hm'
  refine ⟨z,hz,hn,⟨N,hf'⟩,?_⟩
  have ha : 0 ≤ ∑' i, |T y i|^p := tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  unfold normP
  rw [hm',Real.one_rpow,div_one,ht,← Real.div_rpow ha hm.le]
  exact Real.rpow_lt_rpow (div_nonneg ha hm.le) hg (inv_pos.mpr hp0)

theorem restricted_one13 {p : ℝ} (hp : 1 < p) (hq : p < 2) :
    sInf (restricted11 p 1) = zetaSeries p := by
  obtain ⟨y,hy,hf,hm,ht⟩ := finite_attainment13 hp hq 1 (by decide)
  rw [mass13 hp hf,sum_range_one,abs_of_nonneg (hy.1 0)] at hm
  rw [formula13 hp hq hy (by decide : 0 < 1) hf,sum_range_one,hm] at ht
  simpa [Z13,zetaSeries] using ht.symm
theorem logtwo14 : 6927/10000 < Real.log 2 := by
  have a := log_lower8 (x := 13/12) (by norm_num)
  have b := log_lower8 (x := 2/(13/12)^8) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at b
  norm_num at *
  linarith

theorem logratio14 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) :
    Real.log ((1000+321*r)/(1000-358*r)) ≤ r * Real.log 2 := by
  have hd : 0 < 1000-358*r := by linarith
  have he : 0 < 2000-37*r := by linarith
  have hv : 1 ≤ (1000+321*r)/(1000-358*r) := (one_le_div hd).mpr (by linarith)
  let z := ((1000+321*r)/(1000-358*r)-1)/((1000+321*r)/(1000-358*r)+1)
  have hz : z = 679*r/(2000-37*r) := by
    unfold z
    have ha (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        (a/b-1)/(a/b+1) = (a-b)/(a+b) := by
      rw [show a/b+1 = (a+b)/b by field_simp]
      field_simp
    rw [ha _ _ (by positivity) hd, show (1000:ℝ)+321*r-(1000-358*r) = 679*r by ring,
      show (1000:ℝ)+321*r+(1000-358*r) = 2000-37*r by ring]
  have h0 : 0 < z := by rw [hz]; positivity
  have h1 : z ≤ 3427/10000*r := by rw [hz, div_le_iff₀ he]; nlinarith
  have h2 : z^2 ≤ 294/10000 := by nlinarith [show z ≤ 17135/100000 by linarith]
  have h3 : 2*z^3/(3*(1-z^2)) ≤ z*203/10000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left h2 h0.le]
  apply le_trans (log_upper8 hv)
  change 2*z + 2*z^3/(3*(1-z^2)) ≤ _
  linarith [mul_lt_mul_of_pos_left logtwo14 hr]

theorem B14 {p : ℝ} (hp : 1 < p) (hp1 : p ≤ 3/2) :
    barrierB p ≤ 321/500*(p-1) := by
  let r := p-1
  have hr : 0 < r := sub_pos.mpr hp
  have hr1 : r ≤ 1/2 := by unfold r; linarith
  have ht := logratio14 hr hr1
  have hd : 0 < 1000-358*r := by linarith
  rw [Real.log_div (by positivity) hd.ne'] at ht
  have h : (2:ℝ)^(-p) ≤ (1000-358*r)/(2*(1000+321*r)) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by norm_num), Real.log_div hd.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    unfold r at *
    linarith
  have h2 : (2:ℝ)^(-p) < 1 := h.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  rw [le_div_iff₀ (by positivity)] at h
  unfold barrierB
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  unfold r at h
  linarith

theorem level14 : 11545/10000 < level (3/2) := by
  have h : (1:ℝ) < 3/2 := by norm_num
  have e := level_log h
  have a : (2:ℝ)*Real.log (level (3/2)) = Real.log (4/3) := by
    rw [e]
    unfold logLevel
    rw [show (3:ℝ)/2-1=1/2 by norm_num,
      show (4:ℝ)/3=1/((1/2)*(3/2)) by norm_num,
      Real.log_div one_ne_zero (show (1/2:ℝ)*(3/2) ≠ 0 by norm_num), Real.log_one,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have b : level (3/2)^2 = (4:ℝ)/3 := by
    apply (Real.log_injOn_pos (by exact pow_pos (level_pos h) _) (by norm_num : (0:ℝ)<4/3))
    rw [Real.log_pow]
    norm_num
    exact a
  nlinarith [level_pos h]

theorem gap14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) :
    1 + barrierB p - barrierC p < level p := by
  have h : 1 < p := by linarith
  have he : level (3/2) ≤ level p :=
    level_decreases.antitoneOn ⟨hp,by linarith⟩ ⟨by norm_num,by norm_num⟩ hq
  have hc : (p-1)/3 ≤ barrierC p := by
    unfold barrierC
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  linarith [B14 h hq,level14]

theorem ends14 {p k b : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k) (hb : k < b)
    (hu : b ≤ k + 2/3*(p-1)) :
    b/k*(1-(1/p)/k)^(p-1) ≤ phiSlope p (p*(1/p)) ∧
    phiSlope p (p*1) < b/k*(1-1/k)^(p-1) := by
  have hr : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hbk : 1 ≤ b/k := (one_le_div hk0).mpr hb.le
  have hi : 1/p < 1 := (div_lt_one hp0).mpr hp
  constructor
  · have he : phiSlope p 1 = 1 := by
      unfold phiSlope
      rw [div_self hr.ne', Real.one_rpow]
      field_simp
      ring
    rw [mul_one_div_cancel hp0.ne', he]
    have h1 : 1/p ≤ k := by linarith
    have a := rpow_one_add_le_one_add_mul_self (s := -((1/p)/k))
      (by linarith [(div_le_one hk0).mpr h1]) hr.le (by linarith)
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at a
    have h2 : b/k ≤ 1+(p-1)*((1/p)/k) := by
      rw [← mul_div_assoc, div_le_iff₀ hk0, add_mul, div_mul_cancel₀ _ hk0.ne',one_mul]
      have hi2 : 2/3 ≤ 1/p := (le_div_iff₀ hp0).mpr (by linarith)
      linarith only [hu,mul_le_mul_of_nonneg_left hi2 hr.le]
    apply le_trans (mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ b/k))
    have ht : 0 ≤ (p-1)*((1/p)/k) := by positivity
    linarith only [h2,mul_le_mul_of_nonneg_right hbk ht]
  · rw [mul_one]
    have ha : phiSlope p p ≤ p-1 := by
      unfold phiSlope
      rw [sub_self,zero_div,Real.zero_rpow hr.ne',add_zero,div_le_iff₀ hp0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hp.le (by linarith)) hr.le
    have hd : 1/2 ≤ 1-1/k := by linarith [(div_le_iff₀ hk0).mpr (by linarith : (1:ℝ) ≤ 1/2*k)]
    have hx : 1-1/k ≤ 1 := sub_le_self _ (by positivity)
    have he := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1-1/k) hx (by linarith : p-1 ≤ 1)
    rw [Real.rpow_one] at he
    exact lt_of_le_of_lt (by linarith : phiSlope p p ≤ (1-1/k)^(p-1))
      (lt_mul_of_one_lt_left (by linarith) ((one_lt_div hk0).mpr hb))


theorem zero14 {p k b : ℝ} (hp : 1 < p) (hk : 2 ≤ k)
    (hl : 1+barrierB p-barrierC p < level p) (hb : k+barrierC p ≤ b)
    (hu : b ≤ k + barrierB p) :
    Phi p (p*0)+b*(1-0/k)^p ≤ Phi p (p*(1/p))+b*(1-(1/p)/k)^p := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have h₀ : Phi p 0 = -level p := by
    have hs := phi_scalar hp zero_le_one (le_refl (0:ℝ)) hp0.le
    simp only [Real.one_rpow, mul_zero, zero_div, Real.zero_rpow hp0.ne', sub_zero,
      one_mul, mul_one, zero_sub] at hs
    unfold level
    rw [← neg_div, eq_div_iff (coeff_pos hp).ne', mul_comm]
    exact hs
  have h₂ : 0 ≤ 1-1/(p*k) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith))
  rw [mul_zero,h₀,zero_div,sub_zero,Real.one_rpow,mul_one,mul_one_div,div_self hp0.ne',
    Phi_at_one8 hp,zero_add,show 1/p/k = 1/(p*k) by field_simp]
  exact le_trans (by linarith : -level p + b ≤ k-1+barrierC p)
    ((lower_barrier hp hk).trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg h₂ _)))

theorem between14 {p k x y z w : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h1 : w < L12 p k x) (h2 : w ≤ L12 p k z) : w ≤ L12 p k y := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hr : 0 < p-1 := by linarith
  have h0 := hx.trans_lt hxy
  have dx : 0 < 1-x/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dy : 0 < 1-y/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dz : 0 < 1-z/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have hzx : 0 < z-x := by linarith
  let a := (z-y)/(z-x)*(1-x/k)/(1-y/k)
  let b := (y-x)/(z-x)*(1-z/k)/(1-y/k)
  have ha : 0 ≤ a := by unfold a; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) hzx.le) dx.le) dy.le
  have hb : 0 ≤ b := by unfold b; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) hzx.le) dz.le) dy.le
  have kx : 0 < k-x := by linarith
  have ky : 0 < k-y := by linarith
  have kz : 0 < k-z := by linarith
  have hab : a+b=1 := by unfold a b; field_simp; ring
  let X (t : ℝ) := p*t/(1-t/k)
  let Y (t : ℝ) := ((p-p*t)/(p-1))/(1-t/k)
  have i : a*X x + b*X z = X y := by unfold a b X; field_simp; ring
  have j : a*Y x + b*Y z = Y y := by unfold a b Y; field_simp; ring
  have f := chord12 (x := X x) (y := X y) (z := X z) hr (by linarith) ha hb hab (by unfold X; positivity)
    (by unfold X; positivity) (by unfold X; have : 0 < z := (by linarith); positivity) i
  have g := chord12 (x := Y x) (y := Y y) (z := Y z) hr (by linarith) ha hb hab
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dx.le)
    (div_pos (div_pos (by nlinarith) hr) dy)
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dz.le) j
  rw [Lform12 hp hk hx (by linarith),lt_div_iff₀ hp0] at h1
  rw [Lform12 hp hk (by linarith) hz,le_div_iff₀ hp0] at h2
  rw [Lform12 hp hk h0.le (by linarith),le_div_iff₀ hp0]
  unfold X at f
  unfold Y at g
  linarith only [mul_le_mul_of_nonneg_left f hr.le,g,mul_le_mul_of_nonneg_left h1.le ha,
    mul_le_mul_of_nonneg_left h2 hb,congrArg (fun u => u*(w*p)) hab]

theorem station14 {p k b v : ℝ} (hp' : 13/10 ≤ p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hb : k+barrierC p ≤ b) (hu' : b ≤ k+barrierB p)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t)+b*(1-t/k)^p ≤ v)
    (he : ∃ t ∈ Set.Icc (0:ℝ) 1, v = Phi p (p*t)+b*(1-t/k)^p) :
    ∃ t : ℝ, 1/p ≤ t ∧ t ≤ 1 ∧ phiSlope p (p*t) = b/k*(1-t/k)^(p-1) ∧
      Phi p (p*t)+b*(1-t/k)^p = v := by
  have hp : 1 < p := by linarith
  have hu : b ≤ k+2/3*(p-1) := by linarith [B12 hp hq]
  have hend := ends14 hp hq hk (by linarith [hb,(barrierC_bounds hp).1] : k < b) hu
  let F (s : ℝ) := Phi p (p*s) + b*(1-s/k)^p
  let d (s : ℝ) := phiSlope p (p*s)*p + b*(-(1/k)*p*(1-s/k)^(p-1))
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hd (s : ℝ) : HasDerivAt F (d s) s := by
    have z := hasDerivAt_id' s
    have f := (Phi_deriv8 hp (p*s)).comp s (z.const_mul p)
    have g := ((z.div_const k).const_sub 1).rpow_const (p := p) (Or.inr hp.le)
    simpa only [mul_one,Function.comp_def,F,d] using! f.add (g.const_mul b)
  have eq (x : ℝ) : d x = p*(phiSlope p (p*x)-b/k*(1-x/k)^(p-1)) := by unfold d; ring
  have h1 : d 1 < 0 := by rw [eq]; exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr hend.2)
  have hz : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hs (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1/p) (hdx : 0 < d x) :
      0 ≤ d y := by
    have hdpos (t : ℝ) (ht : t ≤ 1) : 0 < (1-t/k)^(p-1) :=
      Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))) _
    rw [eq] at hdx ⊢
    have hx' : b/k < L12 p k x := (lt_div_iff₀ (hdpos x (by linarith))).mpr
      (sub_pos.mp (pos_of_mul_pos_right hdx hp0.le))
    have hz' : b/k ≤ L12 p k (1/p) := (le_div_iff₀ (hdpos _ hz.le)).mpr hend.1
    exact mul_nonneg hp0.le (sub_nonneg.mpr ((le_div_iff₀ (hdpos y (by linarith))).mp
      (between14 hp hq hk hx hxy hy hz.le hx' hz')))
  obtain ⟨t,ht,ht1,e,g⟩ := choose12 (one_div_pos.mpr hp0) hz hd (zero14 hp hk (gap14 hp' hq) hb hu')
    h1 hs hv he
  rw [eq] at e
  exact ⟨t,ht,ht1,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hp0.ne'),g⟩
theorem max14 {p k b v : ℝ} (hp' : 13/10 ≤ p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hb : k+barrierC p ≤ b) (hu' : b ≤ k+barrierB p)
    (hv : ∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t)+b*(1-t/k)^p ≤ v)
    (he : ∃ t ∈ Set.Icc (0:ℝ) 1, v = Phi p (p*t)+b*(1-t/k)^p) :
    BellmanMax p k (fun t => Phi p (p*t)) b v := by
  obtain ⟨t,hl,ht,_,e⟩ := station14 hp' hq hk hb hu' hv he
  exact ⟨hv,t,⟨(one_div_pos.mpr (by linarith : 0 < p)).le.trans hl,ht⟩,hl,e.symm⟩

theorem control14 {p : ℝ} (hp' : 13/10 ≤ p) (hq : p < 3/2) :
    ∃ c, Controls c ∧ (∀ i, 1/p ≤ c i) ∧
      (∀ i : ℕ, phiSlope p (p*c i) = bellmanValue p (i+1)/(i+2:ℝ)*(1-c i/(i+2:ℝ))^(p-1)) ∧
      (∀ i, Phi p (p*c i)+bellmanValue p (i+1)*(1-c i/(i+2:ℝ))^p = bellmanValue p i) := by
  have hp : 1 < p := by linarith
  have hq2 : p < 2 := by linarith
  have hb' (i : ℕ) : (i:ℝ)+2+barrierC p ≤ bellmanValue p (i+1) ∧
      bellmanValue p (i+1) ≤ (i:ℝ)+2+barrierB p := by
    have u := bellmanValue_bounds hp hq2 (i+1)
    rw [Nat.cast_succ] at u
    constructor <;> linarith [u.1,u.2]
  choose c hc using fun i : ℕ => station14 hp' hq.le (by linarith [Nat.cast_nonneg (α := ℝ) i] : 2 ≤ (i:ℝ)+2)
    (hb' i).1 (hb' i).2 ((bellmanValue_majorant hp hq2).2 i) (bellmanValue_attained hp hq2 i)
  have hc0 (i : ℕ) : 1/p ≤ c i := (hc i).1
  have hc1 (i : ℕ) : c i ≤ 1 := (hc i).2.1
  have hpos (i : ℕ) : 0 ≤ c i := (div_nonneg zero_le_one (by linarith : 0 ≤ p)).trans (hc0 i)
  have he (i : ℕ) := (hc i).2.2.1
  have hb (i : ℕ) := (hc i).2.2.2
  have ha : Controls c := by
    refine ⟨fun i => ⟨hpos i,hc1 i⟩, ?_⟩
    intro i
    have h2 := he (i+1)
    have h3 := hb (i+1)
    rw [Nat.cast_succ,show (i:ℝ)+1+2 = (i:ℝ)+2+1 by ring] at h2 h3
    have a := adjacent12 hp hq (by linarith [Nat.cast_nonneg (α := ℝ) i] : 2 ≤ (i:ℝ)+2)
      (hpos i) (hc1 i) (hc0 (i+1)) (hc1 (i+1)) (he i) h2 h3.symm
    rwa [show (i:ℝ)+2-1 = (i:ℝ)+1 by ring] at a
  exact ⟨c,ha,hc0,he,hb⟩

theorem equality14 {p : ℝ} (hp' : 13/10 ≤ p) (hq : p < 3/2) : bellmanValue p 0 = V p := by
  have hp : 1 < p := by linarith
  have hq2 : p < 2 := by linarith
  obtain ⟨c,ha,hc0,he,hb⟩ := control14 hp' hq
  exact le_antisymm (prefix_limit12 hp hq2 ha hc0 (splice12 hp hq ha hc0 he) hb)
    (V_bellman hp hq2)
def step14 (p k b : ℝ) := sSup ((fun t : ℝ => Phi p (p*t) + b*(1-t/k)^p) '' Set.Icc (0:ℝ) 1)

def rec14 (p a : ℝ) : ℕ → ℕ → ℝ
  | 0, i => (i:ℝ)+1+a
  | m+1, i => step14 p (i+2:ℝ) (rec14 p a m (i+1))

theorem step14_spec {p : ℝ} (hp : 1 < p) (k b : ℝ) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, Phi p (p*t)+b*(1-t/k)^p ≤ step14 p k b) ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, step14 p k b = Phi p (p*t)+b*(1-t/k)^p := by
  let f (t : ℝ) := Phi p (p*t) + b * (1-t/k)^p
  have hc : Continuous f := by
    have hr := Real.continuous_rpow_const (q := p) (by linarith)
    have hpt : Continuous (fun t : ℝ => p*t) := continuous_const.mul continuous_id
    exact (continuous_const.mul ((hr.comp hpt).sub
      (hr.comp ((continuous_const.sub hpt).div_const _)))).add
      (continuous_const.mul (hr.comp (continuous_const.sub (continuous_id.div_const _))))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one' ℝ))
    hc.continuousOn
  have hmax : IsGreatest (f '' Set.Icc (0:ℝ) 1) (f t) := by
    refine ⟨⟨t,ht,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm hx
  have he : step14 p k b = f t := hmax.csSup_eq
  exact ⟨fun x hx => (show f x ≤ f t from hm hx).trans_eq he.symm, t,ht,he⟩

theorem step14_mono {p : ℝ} (hp : 1 < p) (i : ℕ) : Monotone (step14 p (i+2:ℝ)) := by
  intro b b' h
  obtain ⟨t,ht,he⟩ := (step14_spec hp (i+2) b).2
  rw [he]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (discount_nonneg i ht))).trans
    ((step14_spec hp (i+2) b').1 t ht)

theorem step14_bounds {p b : ℝ} (hp : 1 < p) (hq : p < 2) (i : ℕ)
    (hl : (↑(i+1 : ℕ):ℝ)+1+barrierC p ≤ b) (hu : b ≤ (↑(i+1 : ℕ):ℝ)+1+barrierB p) :
    (i:ℝ)+1+barrierC p ≤ step14 p (i+2) b ∧ step14 p (i+2) b ≤ (i:ℝ)+1+barrierB p := by
  constructor
  · have ht : 1/p ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr hp.le⟩
    exact (barrier_test hp i).trans (((step14_spec hp (i+2) _).1 _ ht).trans (step14_mono hp i hl))
  · apply (step14_mono hp i hu).trans
    obtain ⟨t,ht,he⟩ := (step14_spec hp (i+2) ((↑(i+1 : ℕ):ℝ)+1+barrierB p)).2
    rw [he]
    exact (affine_majorant hp hq (tangent_g hp hq)).2 i t ht

theorem rec14_bounds {p a : ℝ} (hp : 1 < p) (hq : p < 2)
    (hl : barrierC p ≤ a) (hu : a ≤ barrierB p) (m i : ℕ) :
    (i:ℝ)+1+barrierC p ≤ rec14 p a m i ∧ rec14 p a m i ≤ (i:ℝ)+1+barrierB p := by
  induction m generalizing i with
  | zero => rw [rec14]; constructor <;> linarith
  | succ m ih => exact step14_bounds hp hq i (ih (i+1)).1 (ih (i+1)).2

theorem rec14_brackets {p : ℝ} (hp : 1 < p) (hq : p < 2) (m i : ℕ) :
    rec14 p (barrierC p) m i ≤ bellmanValue p i ∧
      bellmanValue p i ≤ rec14 p (barrierB p) m i := by
  induction m generalizing i with
  | zero => exact bellmanValue_bounds hp hq i
  | succ m ih =>
    have he : step14 p (i+2) (bellmanValue p (i+1)) = bellmanValue p i := by
      obtain ⟨t,ht,he⟩ := (step14_spec hp (i+2) (bellmanValue p (i+1))).2
      exact le_antisymm (he.trans_le ((bellmanValue_majorant hp hq).2 i t ht))
        (bellmanValue_le_of_upper hp hq i (step14_spec hp (i+2) _).1)
    exact ⟨(step14_mono hp i (ih (i+1)).1).trans_eq he,
      he.symm.trans_le (step14_mono hp i (ih (i+1)).2)⟩

theorem rec14_mono {p : ℝ} (hp : 1 < p) (hq : p < 2) (i : ℕ) :
    Monotone (fun m => rec14 p (barrierC p) m i) ∧
    Antitone (fun m => rec14 p (barrierB p) m i) := by
  have h (m i : ℕ) : rec14 p (barrierC p) m i ≤ rec14 p (barrierC p) (m+1) i ∧
      rec14 p (barrierB p) (m+1) i ≤ rec14 p (barrierB p) m i := by
    induction m generalizing i with
    | zero =>
      exact ⟨(rec14_bounds hp hq le_rfl (barrier_order hp hq) 1 i).1,
        (rec14_bounds hp hq (barrier_order hp hq) le_rfl 1 i).2⟩
    | succ m ih => exact ⟨step14_mono hp i (ih (i+1)).1,step14_mono hp i (ih (i+1)).2⟩
  exact ⟨monotone_nat_of_le_succ (fun m => (h m i).1),
    antitone_nat_of_succ_le (fun m => (h m i).2)⟩

theorem rec14_error {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) (m i : ℕ) :
    rec14 p (barrierB p) m i - rec14 p (barrierC p) m i ≤
      (barrierB p-barrierC p) * ((i:ℝ)+2) / ((i:ℝ)+m+2) := by
  have hp1 : 1 < p := by linarith
  have hq2 : p < 2 := by linarith
  have hcb := barrier_order hp1 hq2
  induction m generalizing i with
  | zero =>
    rw [rec14, rec14, Nat.cast_zero, add_zero, add_sub_add_left_eq_sub,
      mul_div_cancel_right₀ _ (by positivity : (i:ℝ)+2 ≠ 0)]
  | succ m ih =>
    have hk : (2:ℝ) ≤ i+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have ha (a : ℝ) (hl : barrierC p ≤ a) (hu : a ≤ barrierB p) :
        BellmanMax p (i+2) (fun t => Phi p (p*t)) (rec14 p a m (i+1)) (rec14 p a (m+1) i) := by
      have h := rec14_bounds hp1 hq2 hl hu m (i+1)
      rw [Nat.cast_succ] at h
      have hs := step14_spec hp1 (i+2) (rec14 p a m (i+1))
      exact max14 hp hq hk (by linarith [h.1]) (by linarith [h.2]) hs.1 hs.2
    have h := rec14_brackets hp1 hq2 m (i+1)
    have gap := (bellman_gap (by linarith : 0 < p) (by linarith : (1:ℝ) < i+2)
      (h.1.trans h.2) (ha _ le_rfl hcb) (ha _ hcb le_rfl)).2
    have b := ih (i+1)
    rw [Nat.cast_succ, le_div_iff₀ (by positivity)] at b
    rw [Nat.cast_succ, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (i:ℝ)+2+1)
    have c := mul_le_mul_of_nonneg_right gap (by positivity : (0:ℝ) ≤ (i:ℝ)+((m:ℝ)+1)+2)
    have d := mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ (i:ℝ)+2)
    linarith only [c,d]
theorem gamma_pos14 : 0 < (20/13-Real.log (13/3)) := by
  have a := log_upper8 (x := 13/3) (by norm_num)
  norm_num at a
  linarith

theorem level_slope14 {p q : ℝ} (hp : 13/10 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3/2) :
    (20/13-Real.log (13/3))*(q-p) ≤ level p - level q := by
  rcases hpq.eq_or_lt with h|h
  · rw [h,sub_self,sub_self,mul_zero]
  have hp1 : 1 < p := by linarith
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope logLevel
    (fun x => Real.log (x/(x-1))-2/x) h
    (fun x hx' => (level_deriv (hp1.trans_le hx'.1)).continuousAt.continuousWithinAt)
    (fun x hx' => level_deriv (hp1.trans hx'.1))
  have h0 : 0 < x := by linarith [hx.1]
  have hr := sub_pos.mpr (hp1.trans hx.1)
  have a := Real.log_le_sub_one_of_pos (show 0 < x/(x-1)/(13/3) by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at a
  have b : x/(x-1)/(13/3)-1 ≤ 2/x-20/13 := by
    field_simp
    nlinarith [hx.1,hx.2,mul_nonneg (show 0 ≤ 10*x-13 by linarith [hx.1])
      (show 0 ≤ 2-x by linarith [hx.2])]
  have c : Real.log (x/(x-1))-2/x ≤ Real.log (13/3)-20/13 := by linarith
  rw [e, div_le_iff₀ (sub_pos.mpr h)] at c
  have hq1 := hp1.trans h
  have d := Real.log_le_sub_one_of_pos (div_pos (level_pos hp1) (level_pos hq1))
  rw [Real.log_div (level_pos hp1).ne' (level_pos hq1).ne',level_log hp1,level_log hq1] at d
  have t : 1 ≤ level q := (one_le_div (coeff_pos hq1)).mpr (hp_bound hq1 (by linarith))
  have l : (20/13-Real.log (13/3))*(q-p)+1 ≤ level p / level q := by linarith
  rw [le_div_iff₀ (level_pos hq1)] at l
  linarith [mul_le_mul_of_nonneg_left t (mul_nonneg gamma_pos14.le (sub_nonneg.mpr hpq))]


theorem asym14 {p : ℝ} (hp : 1 < p) {c : ℕ → ℝ} (hc : Controls c)
    (hl : ∀ i, 1/p ≤ c i) (hu : ∀ i : ℕ, c i ≤ 1/p + 2/(i+2:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun i : ℕ => (i+1:ℝ)^(1/p)*reconstruct c i) atTop (𝓝 K) := by
  have hp0 : 0 < p := by linarith
  let f (i : ℕ) := controlMean c i ^ p * ((i:ℝ)+2)
  let g (i : ℕ) := ((i:ℝ)+(1-p*2))*controlMean c i ^ p
  have h0 (i : ℕ) : 0 ≤ 1-c i/(i+2 : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < i+2)).mpr
      (by linarith [(hc.1 i).2, Nat.cast_nonneg (α := ℝ) i]))
  have hf : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    have hw := bellman_weight hp0
      (by linarith [Nat.cast_nonneg (α := ℝ) i] : (1:ℝ) < i+2) (hl i) (hc.1 i).2
    unfold f
    rw [controlMean, Real.mul_rpow (controlMean_pos hc i).le (h0 i), Nat.cast_succ,
      show (i:ℝ)+1+2 = i+2+1 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (controlMean_pos hc i).le p)
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (controlMean_pos hc i).le p) (by positivity)
  have ht := tendsto_atTop_ciInf hf hb
  obtain ⟨N,hN⟩ := exists_nat_gt (p*2)
  have hpos : 0 < g N := mul_pos (by linarith) (Real.rpow_pos_of_pos (controlMean_pos hc N) _)
  have hg (i : ℕ) (hi : N ≤ i) : g i ≤ g (i+1) := by
    have hi' : (N:ℝ) ≤ i := by exact_mod_cast hi
    have a := divergent_step11 hp (show 2 ≤ (i:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) i])
      (by linarith : p*2 ≤ (i:ℝ)+2) (hc.1 i).2 (hu i)
    unfold g
    rw [controlMean, Real.mul_rpow (controlMean_pos hc i).le (h0 i), Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right a (Real.rpow_nonneg (controlMean_pos hc i).le p)]
  have hk : 0 < iInf f := by
    refine hpos.trans_le (ge_of_tendsto ht ?_)
    filter_upwards [eventually_ge_atTop N] with i hi
    have hgi : g N ≤ g i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact ih.trans (hg n hn)
    refine hgi.trans ?_
    unfold g f
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (controlMean_pos hc i).le p)
  have htop : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have htc : Tendsto c atTop (𝓝 (1/p)) := by
    have hv := (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop htop).const_add (1/p)
    rw [add_zero] at hv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv hl hu
  have hs : Tendsto (fun i => f i ^ (1/p)) atTop (𝓝 ((iInf f)^(1/p))) :=
    (Real.continuous_rpow_const (one_div_pos.mpr hp0).le).continuousAt.tendsto.comp ht
  refine ⟨(iInf f)^(1/p)*(1-1/p), mul_pos (Real.rpow_pos_of_pos hk _)
    (sub_pos.mpr ((div_lt_one hp0).mpr hp)), ?_⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (hs.mul (htc.const_sub 1)).congr' (Eventually.of_forall ?_)
  intro i
  simp only [f,reconstruct,Nat.cast_succ, Real.mul_rpow (Real.rpow_nonneg (controlMean_pos hc i).le p)
    (by positivity : (0:ℝ) ≤ i+2), one_div, Real.rpow_rpow_inv (controlMean_pos hc i).le hp0.ne',
    show (i:ℝ)+1+1 = i+2 by ring]
  ring


theorem rec_cont14 {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc (13/10:ℝ) (3/2))) (m i : ℕ) :
    ContinuousOn (fun p => rec14 p (a p) m i) (Set.Icc (13/10:ℝ) (3/2)) := by
  induction m generalizing i with
  | zero => simpa only [rec14, Pi.add_def] using (continuousOn_const (c := (i:ℝ)+1)).add ha
  | succ m ih =>
    let I := Set.Icc (13/10:ℝ) (3/2)
    let b (p : I) := rec14 p (a p) m (i+1)
    have hb : Continuous b := continuousOn_iff_continuous_restrict.mp (ih (i+1))
    let F (p : I) (t : ℝ) := Phi p (p*t) + b p * (1-t/(i+2:ℝ))^(p:ℝ)
    have hc : Continuous (Function.uncurry F) := by
      let P (x : I × ℝ) := (x.1:ℝ)
      have hp : Continuous P := continuous_subtype_val.comp continuous_fst
      have h1 (x : I × ℝ) : 1 < P x := by
        unfold P
        linarith [show (13/10:ℝ) ≤ x.1.val from x.1.property.1]
      have h0 (x : I × ℝ) : 0 < P x := by linarith [h1 x]
      have hr {f : I × ℝ → ℝ} (hf : Continuous f) :
          Continuous (fun x => (f x) ^ (P x)) := hf.rpow hp (fun x => Or.inr (h0 x))
      have hd := hp.sub (continuous_const (y := (1:ℝ)))
      have ht := hp.mul (continuous_snd (X := I) (Y := ℝ))
      have hz := (hp.sub ht).div hd (fun x => (sub_pos.mpr (h1 x)).ne')
      have hw := hd.div (hp.pow 2) (fun x => pow_ne_zero _ (h0 x).ne')
      exact (hw.mul ((hr ht).sub (hr hz))).add ((hb.comp continuous_fst).mul
        (hr (continuous_const.sub (continuous_snd.div_const _))))
    apply continuousOn_iff_continuous_restrict.mpr
    exact isCompact_Icc.continuous_sSup (K := Set.Icc (0:ℝ) 1) (f := F) hc

theorem lo_cont14 (m : ℕ) :
    ContinuousOn (fun p => rec14 p (barrierC p) m 0) (Set.Icc (13/10:ℝ) (3/2)) := by
  apply rec_cont14 (a := barrierC)
  intro p hp
  have h : 2*p ≠ 0 := by linarith [hp.1]
  unfold barrierC
  exact (show ContinuousAt (fun p : ℝ => (p-1)/(2*p)) p by fun_prop (disch := exact h)).continuousWithinAt

theorem hi_cont14 (m : ℕ) :
    ContinuousOn (fun p => rec14 p (barrierB p) m 0) (Set.Icc (13/10:ℝ) (3/2)) := by
  apply rec_cont14 (a := barrierB)
  intro p hp
  have ne : 1-(2:ℝ)^(-p) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hp.1])).ne'
  apply ContinuousAt.continuousWithinAt
  unfold barrierB
  fun_prop (disch := first | exact ne | norm_num)

theorem between_strict14 {p k x y z w : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 1)
    (h1 : w < L12 p k x) (h2 : w ≤ L12 p k z) : w < L12 p k y := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hr : 0 < p-1 := by linarith
  have h0 := hx.trans_lt hxy
  have dx : 0 < 1-x/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dy : 0 < 1-y/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have dz : 0 < 1-z/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have hzx : 0 < z-x := by linarith
  let a := (z-y)/(z-x)*(1-x/k)/(1-y/k)
  let b := (y-x)/(z-x)*(1-z/k)/(1-y/k)
  have ha0 : 0 < a := div_pos (mul_pos (div_pos (sub_pos.mpr hyz) hzx) dx) dy
  have ha := ha0.le
  have hb : 0 ≤ b := by unfold b; exact div_nonneg (mul_nonneg (div_nonneg (by linarith) hzx.le) dz.le) dy.le
  have kx : 0 < k-x := by linarith
  have ky : 0 < k-y := by linarith
  have kz : 0 < k-z := by linarith
  have hab : a+b=1 := by unfold a b; field_simp; ring
  let X (t : ℝ) := p*t/(1-t/k)
  let Y (t : ℝ) := ((p-p*t)/(p-1))/(1-t/k)
  have i : a*X x + b*X z = X y := by unfold a b X; field_simp; ring
  have j : a*Y x + b*Y z = Y y := by unfold a b Y; field_simp; ring
  have f := chord12 (x := X x) (y := X y) (z := X z) hr (by linarith) ha hb hab (by unfold X; positivity)
    (by unfold X; positivity) (by unfold X; have : 0 < z := (by linarith); positivity) i
  have g := chord12 (x := Y x) (y := Y y) (z := Y z) hr (by linarith) ha hb hab
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dx.le)
    (div_pos (div_pos (by nlinarith) hr) dy)
    (div_nonneg (div_nonneg (by nlinarith) hr.le) dz.le) j
  rw [Lform12 hp hk hx (by linarith),lt_div_iff₀ hp0] at h1
  rw [Lform12 hp hk (by linarith) hz,le_div_iff₀ hp0] at h2
  rw [Lform12 hp hk h0.le (by linarith),lt_div_iff₀ hp0]
  unfold X at f
  unfold Y at g
  linarith only [mul_le_mul_of_nonneg_left f hr.le,g,mul_lt_mul_of_pos_left h1 ha0,
    mul_le_mul_of_nonneg_left h2 hb,congrArg (fun u => u*(w*p)) hab]

theorem left_strict14 {p k b : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hu : b ≤ k+barrierB p) : b/k < L12 p k (1/p) := by
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < k := by linarith
  have hin : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hd : 0 < 1-(1/p)/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have e := (ends14 hp hq hk (by linarith : k < k+2/3*(p-1)) le_rfl).1
  unfold L12
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hd _)]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (by linarith [B14 hp hq]) hk0) (Real.rpow_pos_of_pos hd _)) e

theorem roots_interior14 {p k b t : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hb : k+barrierC p ≤ b) (hu : b ≤ k+barrierB p)
    (ht : 1/p ≤ t) (ht1 : t ≤ 1)
    (he : phiSlope p (p*t) = b/k*(1-t/k)^(p-1)) :
    1/p < t ∧ t < 1 ∧ L12 p k t = b/k := by
  have hk0 : 0 < k := by linarith
  have hd : 0 < 1-t/k := sub_pos.mpr ((div_lt_one hk0).mpr (by linarith))
  have ha : L12 p k t = b/k := by
    unfold L12
    rw [he,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hd _).ne']
  refine ⟨lt_of_le_of_ne ht ?_, lt_of_le_of_ne ht1 ?_, ha⟩
  · intro e
    rw [← e] at ha
    exact (left_strict14 hp hq hk hu).ne ha.symm
  · intro e
    rw [e] at he
    exact (ends14 hp hq hk (by linarith [(barrierC_bounds hp).1] : k < b)
      (by linarith [B14 hp hq])).2.ne he

theorem unique14 {p k b t s : ℝ} (hp : 1 < p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hb : k+barrierC p ≤ b) (hu : b ≤ k+barrierB p)
    (ht : 1/p ≤ t) (ht1 : t ≤ 1) (hs : 1/p ≤ s) (hs1 : s ≤ 1)
    (he : phiSlope p (p*t) = b/k*(1-t/k)^(p-1))
    (hf : phiSlope p (p*s) = b/k*(1-s/k)^(p-1)) : t = s := by
  obtain ⟨h1,_,h2⟩ := roots_interior14 hp hq hk hb hu ht ht1 he
  obtain ⟨h3,_,h4⟩ := roots_interior14 hp hq hk hb hu hs hs1 hf
  have h5 := left_strict14 hp hq hk hu
  have h6 : 0 ≤ 1/p := div_nonneg zero_le_one (by linarith)
  rcases lt_trichotomy t s with a|a|a
  · exact False.elim ((between_strict14 hp hq hk h6 h1 a hs1 h5 h4.ge).ne h2.symm)
  · exact a
  · exact False.elim ((between_strict14 hp hq hk h6 h3 a ht1 h5 h2.ge).ne h4.symm)


theorem critical_asymptotic14 :
    ∃ c, Controls c ∧ (∀ i, 1/critical ≤ c i) ∧
    (∀ i, Phi critical (critical*c i)+bellmanValue critical (i+1)*(1-c i/(i+2:ℝ))^critical =
      bellmanValue critical i) ∧
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun i : ℕ => (i+1:ℝ)^(1/critical)*reconstruct c i) atTop (𝓝 K) := by
  have hp : 1 < critical := by linarith [critical_left]
  have hq : critical < 2 := by linarith [critical_right]
  obtain ⟨c,hc,hl,_,he⟩ := control14 critical_left.le critical_right
  refine ⟨c,hc,hl,he,asym14 hp hc hl ?_⟩
  intro i
  have h := (bellmanValue_bounds hp hq (i+1)).1
  rw [Nat.cast_succ] at h
  apply opt_ratio11 hp critical_right (by linarith [Nat.cast_nonneg (α := ℝ) i])
    (b := bellmanValue critical (i+1)) (by linarith [(barrierC_bounds hp).1]) (hc.1 i).2
  rw [he i]
  exact (bellmanValue_majorant hp hq).2 i

def D14 (p : ℝ) := bellmanValue p 0

theorem uniform14 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ p ∈ Set.Icc (13/10:ℝ) (3/2),
      |rec14 p (barrierC p) m 0 - D14 p| < ε ∧ |rec14 p (barrierB p) m 0 - D14 p| < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_ge_atTop n] with m hm p hp
  have hp1 : 1 < p := by linarith [hp.1]
  have hp2 : p < 2 := by linarith [hp.2]
  have a := rec14_brackets hp1 hp2 m 0
  have g := rec14_error hp.1 hp.2 m 0
  rw [Nat.cast_zero,zero_add,zero_add] at g
  have b : (barrierB p-barrierC p)*2/((m:ℝ)+2) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hm' : 2/ε < (m:ℝ) := hn.trans_le (by exact_mod_cast hm)
    rw [div_lt_iff₀ hε] at hm'
    linarith [B12 hp1 hp.2,(barrierC_bounds hp1).1]
  unfold D14
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [g.trans_lt b,a.1,a.2]

theorem D_cont14 : ContinuousOn D14 (Set.Icc (13/10:ℝ) (3/2)) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨m,hm⟩ := (uniform14 he).exists
  obtain ⟨δ,hδ,h⟩ := Metric.continuousOn_iff.mp (lo_cont14 m) p hp (ε/3) he
  refine ⟨δ,hδ,fun q hq hd => ?_⟩
  have h1 := h q hq hd
  rw [Real.dist_eq,abs_lt] at h1 ⊢
  obtain ⟨a,b⟩ := abs_lt.mp (hm p hp).1
  obtain ⟨c,d⟩ := abs_lt.mp (hm q hq).1
  constructor <;> linarith [h1.1,h1.2]

theorem D_eq14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) : D14 p = V p := by
  rcases hq.eq_or_lt with rfl|h
  · refine le_antisymm ?_ (V_bellman (by norm_num) (by norm_num))
    have h : Tendsto D14 (𝓝[<] (3/2:ℝ)) (𝓝 (D14 (3/2))) := by
      apply (D_cont14 _ ⟨by norm_num,le_rfl⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (by norm_num : (13:ℝ)/10 < 3/2))] with x hx hy
      exact ⟨le_of_lt hy,le_of_lt hx⟩
    apply le_of_tendsto h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (13:ℝ)/10 < 3/2))] with x hx hy
    change x < 3/2 at hx
    change 13/10 < x at hy
    exact (equality14 hy.le hx).trans_le
      (V_monotone ⟨hy.le,by linarith⟩ ⟨by norm_num,by norm_num⟩ hx.le)
  exact equality14 hp h

theorem level_cont14 : ContinuousOn level (Set.Icc (13/10:ℝ) (3/2)) := by
  intro x hx
  have h : 1 < x := by linarith [hx.1]
  have g : Tendsto (fun p => Real.exp (logLevel p)) (𝓝 x) (𝓝 (Real.exp (logLevel x))) := Real.continuous_exp.continuousAt.tendsto.comp (level_deriv h).continuousAt
  rw [← level_log h,Real.exp_log (level_pos h)] at g
  apply ContinuousAt.continuousWithinAt
  apply g.congr'
  filter_upwards [lt_mem_nhds h] with p hp
  rw [← level_log hp,Real.exp_log (level_pos hp)]

theorem D_mono14 : MonotoneOn D14 (Set.Icc (13/10:ℝ) (3/2)) := by
  intro x hx y hy h
  rw [D_eq14 hx.1 hx.2,D_eq14 hy.1 hy.2]
  exact V_monotone ⟨hx.1,by linarith [hx.2]⟩ ⟨hy.1,by linarith [hy.2]⟩ h

theorem critical_root14 : D14 critical = level critical := by
  refine le_antisymm bellman_critical12 ?_
  have hi : critical ∈ Set.Icc (13/10:ℝ) (3/2) := ⟨critical_left.le,critical_right.le⟩
  have hs : Set.Icc (13/10:ℝ) (3/2) ∈ 𝓝[>] critical := by
    apply mem_nhdsWithin_of_mem_nhds
    exact Icc_mem_nhds critical_left critical_right
  apply le_of_tendsto_of_tendsto ((level_cont14 _ hi).mono_of_mem_nhdsWithin hs)
    ((D_cont14 _ hi).mono_of_mem_nhdsWithin hs)
  filter_upwards [self_mem_nhdsWithin,hs] with x hx h
  have hp : 1 < x := by linarith [h.1]
  have hq : x < 2 := by linarith [h.2]
  rw [D_eq14 h.1 h.2]
  exact le_of_not_ge fun he => (not_le.mpr (show critical < x from hx))
    ((phase_transition hp hq).mp ((original_threshold hp hq).mpr he))

theorem unique_root14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) :
    D14 p = level p ↔ p = critical := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ critical_root14⟩
  have h1 : 1 < p := by linarith
  have h2 : p < 2 := by linarith
  rw [D_eq14 hp hq] at h
  have ha := (phase_transition h1 h2).mp ((original_threshold h1 h2).mpr h.le)
  apply le_antisymm ha
  by_contra! hb
  have hc := critical_root14
  rw [D_eq14 critical_left.le critical_right.le] at hc
  linarith [phase_gap hp hb (by linarith [critical_right])]

theorem finite_root14 (m : ℕ) :
    ∃ p ∈ Set.Ioo (13/10:ℝ) (3/2), rec14 p (barrierC p) m 0 = level p := by
  let F (x : ℝ) := rec14 x (barrierC x) m 0 - level x
  have h : ContinuousOn F (Set.Icc (13/10:ℝ) (3/2)) := (lo_cont14 m).sub level_cont14
  have ha : F (13/10) < 0 := by
    have b := (rec14_bounds (p := 13/10) (by norm_num) (by norm_num) le_rfl
      (barrier_order (by norm_num) (by norm_num)) m 0).2
    rw [Nat.cast_zero,zero_add] at b
    exact sub_neg.mpr (b.trans_lt (small_barrier9 (by norm_num) le_rfl))
  have hb : 0 < F (3/2) := by
    have b := (rec14_bounds (p := 3/2) (by norm_num) (by norm_num) le_rfl
      (barrier_order (by norm_num) (by norm_num)) m 0).1
    rw [Nat.cast_zero,zero_add] at b
    exact sub_pos.mpr (upper_endpoint9.trans_le b)
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc (by norm_num) h
    (show (0:ℝ) ∈ Set.Icc (F (13/10)) (F (3/2)) from ⟨ha.le,hb.le⟩)
  refine ⟨p,⟨lt_of_le_of_ne hp.1 ?_,lt_of_le_of_ne hp.2 ?_⟩,sub_eq_zero.mp he⟩
  · intro e; subst p; exact ha.ne he
  · intro e; subst p; exact hb.ne he.symm

theorem finite_root_error14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) (m : ℕ)
    (he : rec14 p (barrierC p) m 0 = level p) :
    0 ≤ p-critical ∧
    p-critical ≤ (rec14 p (barrierB p) m 0 - rec14 p (barrierC p) m 0) /
      (20/13-Real.log (13/3)) ∧
    (rec14 p (barrierB p) m 0 - rec14 p (barrierC p) m 0) / (20/13-Real.log (13/3)) ≤
      2*(barrierB p-barrierC p)/((20/13-Real.log (13/3))*((m:ℝ)+2)) := by
  have hi : p ∈ Set.Icc (13/10:ℝ) (3/2) := ⟨hp,hq⟩
  have hc : critical ∈ Set.Icc (13/10:ℝ) (3/2) := ⟨critical_left.le,critical_right.le⟩
  have a := rec14_brackets (by linarith : 1 < p) (by linarith) m 0
  change _ ≤ D14 p ∧ D14 p ≤ _ at a
  have hl : critical ≤ p := by
    by_contra! h
    have b := level_decreases (show p ∈ Set.Ico (13/10:ℝ) 2 from ⟨hp,by linarith⟩)
      ⟨critical_left.le,by linarith [critical_right]⟩ h
    linarith [a.1,D_mono14 hi hc h.le,critical_root14]
  refine ⟨sub_nonneg.mpr hl,?_,?_⟩
  · rw [le_div_iff₀ gamma_pos14]
    linarith [level_slope14 critical_left.le hl hq,D_mono14 hc hi hl,critical_root14,a.2]
  · have b := rec14_error hp hq m 0
    rw [Nat.cast_zero,zero_add,zero_add,mul_comm (barrierB p-barrierC p)] at b
    rw [mul_comm (20/13-Real.log (13/3)),← div_div]
    exact div_le_div_of_nonneg_right b gamma_pos14.le

theorem stationary_root14 {p k b : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) (hk : 2 ≤ k)
    (hb : k+barrierC p ≤ b) (hu : b ≤ k+barrierB p) :
    ∃ t ∈ Set.Ioo (1/p) 1, L12 p k t = b/k ∧
      step14 p k b = Phi p (p*t)+b*(1-t/k)^p ∧
      ∀ s ∈ Set.Ioo (1/p) 1, L12 p k s = b/k → t = s := by
  have h1 : 1 < p := by linarith
  obtain ⟨hv,he⟩ := step14_spec h1 k b
  obtain ⟨t,ht,ht1,e,g⟩ := station14 hp hq hk hb hu hv he
  obtain ⟨a,d,l⟩ := roots_interior14 h1 hq hk hb hu ht ht1 e
  refine ⟨t,⟨a,d⟩,l,g.symm,?_⟩
  intro s hs h
  apply unique14 h1 hq hk hb hu ht ht1 hs.1.le hs.2.le e
  exact (div_eq_iff (Real.rpow_pos_of_pos (sub_pos.mpr
    ((div_lt_one (by linarith : 0 < k)).mpr (by linarith [hs.2] : s < k))) (p-1)).ne').mp h

theorem root_formula14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) :
    D14 p = (p-1)^(1-p : ℝ)/p^(2-p : ℝ) ↔ p = critical := by
  have h : 1 < p := by linarith
  have h0 : 0 < p := by linarith
  have hr := sub_pos.mpr h
  have e : level p = (p-1)^(1-p : ℝ)/p^(2-p : ℝ) := by
    apply Real.log_injOn_pos (level_pos h) (show 0 < (p-1)^(1-p : ℝ)/p^(2-p : ℝ) by positivity)
    rw [level_log h,Real.log_div (by positivity) (by positivity),Real.log_rpow hr,Real.log_rpow h0]
    unfold logLevel
    ring
  rw [← e]
  exact unique_root14 hp hq

theorem D_error14 {p : ℝ} (hp : 13/10 ≤ p) (hq : p ≤ 3/2) (m : ℕ) :
    0 ≤ D14 p - rec14 p (barrierC p) m 0 ∧
    D14 p - rec14 p (barrierC p) m 0 ≤ 2*(barrierB p-barrierC p)/((m:ℝ)+2) := by
  have g := rec14_error hp hq m 0
  rw [Nat.cast_zero,zero_add,zero_add,mul_comm (barrierB p-barrierC p)] at g
  have a := rec14_brackets (by linarith : 1 < p) (by linarith) m 0
  exact ⟨sub_nonneg.mpr a.1,(sub_le_sub a.2 le_rfl).trans g⟩

theorem R_formula14 {p k t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    L12 p k t = (t^(p-1)+M p^p*(1-t)^(p-1))/(Acoeff p*(1-t/k)^(p-1)) := by
  rw [← powSlope12 hp ht ht1, mul_div_mul_left _ _ (coeff_pos hp).ne']
  rfl
end
#print axioms inv_nonneg
#print axioms reduction
#print axioms tail_inv
#print axioms recover
#print axioms cone_direction
#print axioms mean_step
#print axioms ratio_step
#print axioms admissible
#print axioms cone_null
#print axioms tail_nonneg
#print axioms cone_iff
#print axioms comparison_iff
#print axioms cut_cone
#print axioms cut_agrees
#print axioms finite_test
#print axioms sharp_reduction
#print axioms coeff_eq
#print axioms phi_scalar
#print axioms mean_bounds
#print axioms phi_coord
#print axioms coeff_pos
#print axioms fundamental
#print axioms strict_criterion
#print axioms endpoint_eq
#print axioms root_error
#print axioms spike_mass
#print axioms spike_cone
#print axioms spike_image
#print axioms spike_output
#print axioms zeta_lower
#print axioms zeta_original
#print axioms output_of_prefix
#print axioms telescope
#print axioms boundary_from_steps
#print axioms ratio_range
#print axioms ratio_formula
#print axioms majorant_step
#print axioms majorant_bound
#print axioms strict_deficit
#print axioms transport_abel
#print axioms transport_crossing
#print axioms transport_first_hit
#print axioms transport_series
#print axioms transport_factor
#print axioms transport_ratio
#print axioms bellman_weight
#print axioms bellman_gap
#print axioms bellman_contraction
#print axioms barrierB_bounds
#print axioms barrier_discount
#print axioms upper_barrier
#print axioms affine_majorant
#print axioms affine_estimate
#print axioms ratio_admissible
#print axioms hp_bound
#print axioms barrierC_bounds
#print axioms lower_discount
#print axioms lower_barrier
#print axioms bellman_point_deficit
#print axioms majorant_rigidity
#print axioms majorant_strict_step
#print axioms aux_deriv
#print axioms aux_max
#print axioms tangent_phi
#print axioms tangent_g
#print axioms boundary_normalized
#print axioms fundamental_normalized
#print axioms strict_normalized
#print axioms functional_upper
#print axioms values_nonempty
#print axioms values_bdd
#print axioms objective_le_V
#print axioms V_majorant
#print axioms V_upper
#print axioms V_criterion
#print axioms V_deficit
#print axioms reconstruct_mean
#print axioms controlMean_pos
#print axioms reconstruct_ratio
#print axioms reconstruct_order
#print axioms reconstruct_unique
#print axioms reconstruct_finite
#print axioms reconstruct_cone
#print axioms scaled_admissible
#print axioms transported_witness
#print axioms power_scale
#print axioms cone_scale
#print axioms cone_normalize
#print axioms T_scale
#print axioms boundary_full
#print axioms escape_excluded
#print axioms maximizing_limit_nonzero
#print axioms maximizing_mass_gap
#print axioms barrier_test
#print axioms barrier_order
#print axioms bellmanCandidate_upper
#print axioms bellmanCandidate_lower
#print axioms bellmanValue_bounds
#print axioms bellmanValue_le
#print axioms discount_nonneg
#print axioms bellmanValue_majorant
#print axioms bellmanValue_le_of_upper
#print axioms bellmanValue_attained
#print axioms V_bellman
#print axioms U_range
#print axioms mean_U_step
#print axioms V_transport
#print axioms V_full_bound
#print axioms original_threshold
#print axioms V_strict_nonattainment
#print axioms tail_barrier
#print axioms tail_sum_lower
#print axioms log_lower8
#print axioms log_upper8
#print axioms slope_deriv
#print axioms slope_nonneg
#print axioms Phi_deriv8
#print axioms Phi_at_one8
#print axioms Phi_compare8
#print axioms sign8_upper_aux
#print axioms sign8_poly
#print axioms sign8_log
#print axioms sign8_lower_aux
#print axioms sign8_first
#print axioms scalar_sign8
#print axioms tail_decay
#print axioms tail_weight_summable
#print axioms tail_weight_zero
#print axioms tail_product_estimate
#print axioms slope_mvt8
#print axioms scalar_comparison
#print axioms V_monotone
#print axioms level_pos
#print axioms level_log
#print axioms level_deriv
#print axioms level_decreases
#print axioms phase_gap
#print axioms propagate_failure
#print axioms strict_below_valid
#print axioms unique_phase_zero
#print axioms small9_log_two
#print axioms small9_log_ten
#print axioms small9_log_affine
#print axioms small9_level
#print axioms small9_log_ratio
#print axioms small9_B
#print axioms small9
#print axioms small_barrier9
#print axioms failure_finite_iff
#print axioms finite_power_continuous
#print axioms failure_open
#print axioms failure_set_open
#print axioms valid_of_left_interval
#print axioms tail_mean9
#print axioms tail_cone9
#print axioms tail9
#print axioms lower9
#print axioms slope_limit9
#print axioms upper_endpoint9
#print axioms right_valid9
#print axioms V_lower9
#print axioms small_valid9
#print axioms good_nonempty9
#print axioms good_upper9
#print axioms critical_left
#print axioms critical_valid
#print axioms critical_right
#print axioms phase_transition
#print axioms subcritical_strict
#print axioms test_constant9
#print axioms sharp_lower9
#print axioms optimal_phase
#print axioms strict_above9
#print axioms best_power_least
#print axioms best_power_transition
#print axioms bestConstant_spec
#print axioms theoremA_first
#print axioms unique_phase_boundary
#print axioms subcritical_original
#print axioms mean_lower10
#print axioms mean_antitone10
#print axioms mean_summable10
#print axioms mean_decay10
#print axioms pot_mono10
#print axioms pot_limit10
#print axioms C_cont10
#print axioms T_cont10
#print axioms pot_cont10
#print axioms near_max10
#print axioms exists_max10
#print axioms subsequence10
#print axioms attainment10
#print axioms attainment_original10
#print axioms slope11
#print axioms divergent_step11
#print axioms divergent11
#print axioms opt_ratio11
#print axioms bellman_strict11
#print axioms strong11
#print axioms compact_extremizers11
#print axioms tangent11
#print axioms hardy_step11
#print axioms hardy_prefix11
#print axioms finite_error11
#print axioms one_add_barrierB11
#print axioms compare11
#print axioms approximation11
#print axioms critical_strict11
#print axioms logratio12
#print axioms B12
#print axioms chord12
#print axioms Lform12
#print axioms between12
#print axioms choose12
#print axioms ends12
#print axioms zero12
#print axioms station12
#print axioms powSlope12
#print axioms adj_factor12
#print axioms adj_psi12
#print axioms adj12
#print axioms adj_second12
#print axioms adjacent12
#print axioms prefix_tail12
#print axioms prefix12
#print axioms control_decay12
#print axioms prefix_limit12
#print axioms scaled_slope12
#print axioms terminal12
#print axioms splice12
#print axioms bellman_eq_V12
#print axioms bellman_critical12
#print axioms critical_original12
#print axioms normP_eq12
#print axioms attainment_iff12
#print axioms theoremA
#print axioms summable13
#print axioms zeta_block13
#print axioms large13
#print axioms mask_sum13
#print axioms mask_le13
#print axioms mass_change13
#print axioms block_cone13
#print axioms block_sum13
#print axioms block_mass13
#print axioms block_head13
#print axioms block_tail13
#print axioms gain13
#print axioms improve13
#print axioms finite_strict13
#print axioms strict_zeta13
#print axioms mass13
#print axioms formula13
#print axioms near_max13
#print axioms exists_max13
#print axioms finite_attainment13
#print axioms restricted_strict13
#print axioms restricted_mono13
#print axioms restricted_limit13
#print axioms quotient_gain13
#print axioms restricted_one13
#print axioms logtwo14
#print axioms logratio14
#print axioms B14
#print axioms level14
#print axioms gap14
#print axioms ends14
#print axioms zero14
#print axioms between14
#print axioms station14
#print axioms max14
#print axioms control14
#print axioms equality14
#print axioms step14_spec
#print axioms step14_mono
#print axioms step14_bounds
#print axioms rec14_bounds
#print axioms rec14_brackets
#print axioms rec14_mono
#print axioms rec14_error
#print axioms gamma_pos14
#print axioms level_slope14
#print axioms asym14
#print axioms rec_cont14
#print axioms lo_cont14
#print axioms hi_cont14
#print axioms between_strict14
#print axioms left_strict14
#print axioms roots_interior14
#print axioms unique14
#print axioms critical_asymptotic14
#print axioms uniform14
#print axioms D_cont14
#print axioms D_eq14
#print axioms level_cont14
#print axioms D_mono14
#print axioms critical_root14
#print axioms unique_root14
#print axioms finite_root14
#print axioms finite_root_error14
#print axioms stationary_root14
#print axioms root_formula14
#print axioms D_error14
#print axioms R_formula14
end ArithmeticMeans
