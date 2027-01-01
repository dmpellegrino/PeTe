import ArithmeticMeans
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

open Filter Finset Topology
namespace ArithmeticMeans
noncomputable section

def grid51 (m : ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ := ⌊(m:ℝ)*y i⌋₊ / (m:ℝ)

theorem unit51 {p : ℝ} (hp : 1 < p) {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) :
    1 ≤ normP p y := by
  have b := hy.2.2.sum_le_tsum {0} (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp [h] at b
  have h0 : 0 < p := by linarith
  exact Real.one_le_rpow b (by positivity)

theorem mesh51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N m : ℕ} (hm : 0 < m)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (hf : ∀ i ≥ N, y i = 0) :
    let z := grid51 m y
    Cone p z ∧ z 0 = 1 ∧ (∀ i ≥ N, z i = 0) ∧
      normP p (T y) / normP p y ≤ normP p (T z) / normP p z +
        p/(p-1) * (N:ℝ)^(p⁻¹) / m := by
  let z := grid51 m y
  let w := fun i : ℕ => if i < N then 1/(m:ℝ) else 0
  have h0 : 0 < p := by linarith
  have m0 : 0 < (m:ℝ) := by positivity
  have z0 : z 0 = 1 := by simp [z,grid51,h,m0.ne']
  have zn (i) : 0 ≤ z i := by unfold z grid51; positivity
  have zf (i) (hi : N ≤ i) : z i = 0 := by simp [z,grid51,hf i hi]
  have zl (i) : z i ≤ y i := by
    apply (div_le_iff₀ m0).2
    rw [mul_comm (y i)]
    exact Nat.floor_le (mul_nonneg m0.le (hy.1 i))
  have zc : Cone p z := by
    refine ⟨zn, fun i j hij => div_le_div_of_nonneg_right ?_ m0.le, ?_⟩
    · exact Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_left (hy.2.1 hij) m0.le))
    · apply summable_of_ne_finset_zero (s := range N)
      intro i hi
      rw [zf i (by simpa using hi),abs_zero,Real.zero_rpow h0.ne']
  have wf (i) (hi : N ≤ i) : w i = 0 := if_neg (not_lt.mpr hi)
  have wc : Cone p w := by
    refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
    · unfold w; split <;> positivity
    · unfold w; split_ifs <;> first | omega | positivity | exact le_rfl
    · apply summable_of_ne_finset_zero (s := range N)
      intro i hi
      rw [wf i (by simpa using hi),abs_zero,Real.zero_rpow h0.ne']
  refine ⟨zc,z0,zf,?_⟩
  have yw (i) : y i ≤ z i + w i := by
    by_cases hi : i < N
    · unfold w z grid51
      rw [if_pos hi, ← add_div, le_div_iff₀ m0, mul_comm]
      exact (Nat.lt_floor_add_one _).le
    · simp [hf i (le_of_not_gt hi), zf i (le_of_not_gt hi), wf i (le_of_not_gt hi)]
  have cw (i) := (wc.1 _).trans (mean_lower10 wc i)
  have ty (i) : |T y i| ≤ |T z i| + C w i := by
    have a := sum_le_sum (s := range (i+1)) (fun j _ => yw j)
    rw [sum_add_distrib] at a
    have b := div_le_div_of_nonneg_right a (show 0 ≤ (i:ℝ)+1 by positivity)
    rw [add_div] at b
    unfold T
    rw [abs_of_nonneg (sub_nonneg.mpr (mean_lower10 hy i)),abs_of_nonneg (sub_nonneg.mpr (mean_lower10 zc i))]
    unfold C
    linarith only [b,zl (i+1)]
  have ws := mean_summable10 hp hq wc
  have wt : (∑' i, C w i ^ p) ≤ (p/(p-1))^p * ((N:ℝ)*(1/(m:ℝ))^p) := by
    have e : (∑' i, |w i|^p) = (N:ℝ)*(1/(m:ℝ))^p := by
      rw [mass13 hp wf]
      exact (sum_congr rfl (fun i hi => show |w i|^p = (1/(m:ℝ))^p by
        rw [show w i = 1/(m:ℝ) from if_pos (mem_range.mp hi),abs_of_pos (by positivity)])).trans (by simp)
    rw [← e]
    exact le_of_tendsto_of_tendsto ws.hasSum.tendsto_sum_nat
      (wc.2.2.hasSum.tendsto_sum_nat.const_mul _) (Eventually.of_forall (hardy_prefix11 hp wc))
  have d := Real.Lp_add_le_tsum_of_nonneg hp.le (fun i => abs_nonneg (T z i)) cw
    (boundary_full hp hq zc).1 ws
  simp only [one_div] at d
  have a := (boundary_full hp hq hy).1.tsum_le_tsum
    (fun i => Real.rpow_le_rpow (abs_nonneg _) (ty i) h0.le) d.1
  have b := (Real.rpow_le_rpow (by positivity) a (_root_.inv_nonneg.mpr h0.le)).trans d.2
  have c := Real.rpow_le_rpow (tsum_nonneg (fun i => Real.rpow_nonneg (cw i) p)) wt (_root_.inv_nonneg.mpr h0.le)
  have r : 0 < p/(p-1) := by exact div_pos h0 (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv r.le h0.ne',
      Real.mul_rpow (by positivity) (by positivity),Real.rpow_rpow_inv (by positivity) h0.ne'] at c
  have yz : normP p z ≤ normP p y := by
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply zc.2.2.tsum_le_tsum _ hy.2.2
    intro i
    rw [abs_of_nonneg (zn i),abs_of_nonneg (hy.1 i)]
    exact Real.rpow_le_rpow (zn i) (zl i) h0.le
  have uz := unit51 hp zc z0
  have uy := uz.trans yz
  have tz : 0 ≤ normP p (T z) := by unfold normP; positivity
  have e : normP p (T y) ≤ normP p (T z) + p/(p-1) * (N:ℝ)^p⁻¹ / m :=
    b.trans (add_le_add le_rfl (c.trans (by apply le_of_eq; ring)))
  refine (div_le_div_of_nonneg_right e (by linarith : 0 ≤ normP p y)).trans ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left tz (by linarith) yz)
    (div_le_self (by positivity) uy)

theorem step51 {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    1/(x+1)^p ≤ x^(1-p)/(p-1) - (x+1)^(1-p)/(p-1) := by
  have h := tangent11 hp (show 0 ≤ 1/(x+1) by positivity) (show 0 ≤ 1/x by positivity)
  rw [Real.rpow_sub_one (by positivity : 1/(x+1) ≠ 0),
      Real.div_rpow (by norm_num) (by positivity), Real.div_rpow (by norm_num) hx.le,
      Real.one_rpow] at h
  have h1 (t : ℝ) (ht : 0 < t) : t^(1-p) = t / t^p := by
    rw [Real.rpow_sub ht,Real.rpow_one]
  rw [h1 x hx,h1 _ (by positivity)]
  have r : 0 < p-1 := by linarith
  field_simp at h ⊢
  linarith only [h]

theorem zetaTail51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {L : ℕ} (hl : 0 < L) :
    Z13 p (L+1) ≤ (L:ℝ)^(1-p)/(p-1) := by
  let f (i : ℕ) := ((i:ℝ)+L)^(1-p)/(p-1)
  have r : 0 < p-1 := by linarith
  apply le_of_tendsto (summable13 hp hq (Nat.succ_pos L)).hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro n
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      rw [← add_assoc,show (i:ℝ)+1+L = i+L+1 by ring]
      exact step51 hp (by positivity)
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ _ := by
      have hn : 0 ≤ f n := by unfold f; positivity
      simpa [f] using sub_le_self (f 0) hn

def finiteRatio51 (p : ℝ) (L : ℕ) (y : ℕ → ℝ) :=
  (∑ i ∈ range L, |T y i| ^ p) ^ p⁻¹ / normP p y

theorem truncate51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N L : ℕ} (hn : 0 < N) (hl : N ≤ L)
    {y : ℕ → ℝ} (hy : Cone p y) (h : y 0 = 1) (hf : ∀ i ≥ N, y i = 0) :
    finiteRatio51 p L y ≤ normP p (T y) / normP p y ∧
    normP p (T y) / normP p y ≤ finiteRatio51 p L y +
      (((N:ℝ)/L)^(p-1)/(p-1))^p⁻¹ := by
  have h0 : 0 < p := by linarith
  have r : 0 < p-1 := by linarith
  have hL : 0 < L := hn.trans_le hl
  have u : 0 < normP p y := lt_of_lt_of_le zero_lt_one (unit51 hp hy h)
  have a := formula13 hp hq hy (Nat.succ_pos L) (fun i hi => hf i (by omega))
  rw [Nat.succ_sub_one, ← show ∑ i ∈ range N, y i = ∑ i ∈ range (L+1), y i from
    sum_subset (range_mono (by omega)) (fun i _ hi => hf i (by simpa using hi))] at a
  have s := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range N) hp.le (fun i _ => hy.1 i)
  rw [card_range] at s
  have sm : (∑ i ∈ range N, y i ^ p) = ∑' i, |y i| ^ p := by
    rw [mass13 hp hf]
    exact sum_congr rfl fun i _ => by rw [abs_of_nonneg (hy.1 i)]
  rw [sm] at s
  have zn : 0 ≤ Z13 p (L+1) := tsum_nonneg (fun i => by positivity)
  have b := mul_le_mul s (zetaTail51 hp hq hL) zn (by positivity)
  let E := ((N:ℝ)/L)^(p-1)/(p-1)
  have ep : 0 ≤ E := by unfold E; positivity
  have eq : (N:ℝ)^(p-1) * (∑' i, |y i| ^ p) * ((L:ℝ)^(1-p)/(p-1)) =
      E * (∑' i, |y i| ^ p) := by
    unfold E
    rw [Real.div_rpow (by positivity) (by positivity),show 1-p = -(p-1) by ring,
      Real.rpow_neg (by positivity)]
    ring
  rw [eq] at b
  unfold finiteRatio51
  constructor
  · apply div_le_div_of_nonneg_right _ u.le
    exact Real.rpow_le_rpow (by positivity)
      ((boundary_full hp hq hy).1.sum_le_tsum _ (fun i _ => by positivity)) (by positivity)
  rw [div_le_iff₀ u,add_mul,div_mul_cancel₀ _ u.ne']
  unfold normP
  rw [a]
  have sn : 0 ≤ ∑ i ∈ range N, y i := sum_nonneg (fun i _ => hy.1 i)
  have sp := Real.rpow_nonneg sn p
  refine (Real.rpow_le_rpow (add_nonneg (by positivity) (mul_nonneg sp zn)) (add_le_add le_rfl b) (by positivity : 0 ≤ p⁻¹)).trans ?_
  rw [← Real.mul_rpow ep (by positivity)]
  exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by positivity)
    (inv_le_one_of_one_le₀ hp.le)

def nodes51 (p : ℝ) (N m : ℕ) : Set (ℕ → ℝ) :=
  {y | Cone p y ∧ y 0 = 1 ∧ (∀ i ≥ N, y i = 0) ∧
    ∀ i, ∃ k : ℕ, k ≤ m ∧ y i = (k:ℝ)/m}

theorem nodesFinite51 (p : ℝ) (N m : ℕ) : (nodes51 p N m).Finite := by
  let D (f : Fin N → Fin (m+1)) (i : ℕ) : ℝ :=
    if hi : i < N then ((f ⟨i,hi⟩).val:ℝ)/m else 0
  apply (Set.finite_range D).subset
  intro y hy
  choose k hk he using hy.2.2.2
  refine ⟨fun i => ⟨k i,Nat.lt_succ_of_le (hk i)⟩,?_⟩
  funext i
  unfold D
  split
  · exact (he i).symm
  · exact (hy.2.2.1 i (by omega)).symm

theorem normalizedMax51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N : ℕ} (hn : 0 < N) :
    ∃ y, Cone p y ∧ y 0 = 1 ∧ (∀ i ≥ N, y i = 0) ∧
      normP p (T y) / normP p y = (sInf (restricted11 p N))^p⁻¹ := by
  have h0 : 0 < p := by linarith
  obtain ⟨x,hx,hf,hm,ht⟩ := finite_attainment13 hp hq N hn
  obtain ⟨y,hy,hu,e⟩ := cone_normalize h0 hx
  have h1 : 0 < x 0 := by
    by_contra! ha
    have hz : x = 0 := by
      ext i
      exact le_antisymm ((hx.2.1 (Nat.zero_le i)).trans ha) (hx.1 i)
    simp [hz,Real.zero_rpow h0.ne'] at hm
  have hs (i) : x i = x 0 * y i := congrFun e i
  refine ⟨y,hy,hu,fun i hi => (mul_eq_zero.mp ((hs i).symm.trans (hf i hi))).resolve_left h1.ne',?_⟩
  have cm := (power_scale h1.le hy.2.2).tsum_eq
  have ct := (power_scale h1.le (boundary_full hp hq hy).1).tsum_eq
  have te (i) : T x i = x 0 * T y i := (congrArg (fun f => T f i) e).trans (T_scale _ _ _)
  simp_rw [← te] at ct
  rw [ht] at ct
  simp_rw [← hs] at cm
  rw [hm] at cm
  have u := unit51 hp hy hu
  rw [div_eq_iff (by linarith : normP p y ≠ 0),ct]
  unfold normP
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_rpow_inv h1.le h0.ne']
  have c := congrArg (fun a : ℝ => a ^ p⁻¹) cm
  simp only [Real.one_rpow,Real.mul_rpow (Real.rpow_nonneg h1.le p) (by positivity : 0 ≤ ∑' i, |y i|^p),
    Real.rpow_rpow_inv h1.le h0.ne'] at c
  conv_lhs => rw [← one_mul ((∑' i, |T y i| ^ p) ^ p⁻¹), c]
  ring

theorem gridMax51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N m L : ℕ} (hn : 0 < N)
    (hm : 0 < m) (hl : N ≤ L) :
    ∃ G, IsGreatest (finiteRatio51 p L '' nodes51 p N m) G ∧
      0 ≤ (sInf (restricted11 p N))^p⁻¹ - G ∧
      (sInf (restricted11 p N))^p⁻¹ - G ≤
      p/(p-1) * (N:ℝ)^p⁻¹ / m + (((N:ℝ)/L)^(p-1)/(p-1))^p⁻¹ := by
  obtain ⟨y,hy,h1,hf,he⟩ := normalizedMax51 hp hq hn
  obtain ⟨hz,hu,hs,ha⟩ := mesh51 hp hq hm hy h1 hf
  have hnode : grid51 m y ∈ nodes51 p N m := by
    refine ⟨hz,hu,hs,fun i => ⟨⌊(m:ℝ)*y i⌋₊,?_,rfl⟩⟩
    have a := Nat.floor_mono (mul_le_mul_of_nonneg_left ((hy.2.1 (Nat.zero_le i)).trans h1.le)
      (Nat.cast_nonneg m : 0 ≤ (m:ℝ)))
    simpa using a
  have f := nodesFinite51 p N m
  obtain ⟨z,hz1,hz2⟩ := Finset.exists_max_image f.toFinset (finiteRatio51 p L) ⟨_,f.mem_toFinset.mpr hnode⟩
  let G := finiteRatio51 p L z
  have hG : IsGreatest (finiteRatio51 p L '' nodes51 p N m) G := by
    refine ⟨Set.mem_image_of_mem _ (f.mem_toFinset.mp hz1),?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hz2 w (f.mem_toFinset.mpr hw)
  refine ⟨G,hG,sub_nonneg.mpr ?_,?_⟩
  · have hv := f.mem_toFinset.mp hz1
    let v := z
    refine (truncate51 hp hq hn hl hv.1 hv.2.1 hv.2.2.1).1.trans ?_
    have u := unit51 hp hv.1 hv.2.1
    rw [div_le_iff₀ (by linarith : 0 < normP p v)]
    have a := (approximation11 hp hq N hn).1.1
    have b := (a.2 v hv.1 hv.2.2.1).2
    have c := Real.rpow_le_rpow (by positivity) b (by exact _root_.inv_nonneg.mpr (lt_trans zero_lt_one hp).le : 0 ≤ p⁻¹)
    rw [Real.mul_rpow a.1 (by positivity)] at c
    exact c
  · have d := (truncate51 hp hq hn hl hz hu hs).2
    have u := hG.2 (Set.mem_image_of_mem _ hnode)
    rw [← he]
    linarith only [d,u,ha]

/-- Section 6. The finite maximum uses N input entries, mesh 1/m and L output entries. -/
theorem certifiedApproximation51 {p : ℝ} (hp : 1 < p) (hq : p < 2) {N m L : ℕ}
    (hn : 0 < N) (hm : 0 < m) (hl : N ≤ L) :
    ∃ G, IsGreatest (finiteRatio51 p L '' nodes51 p N m) G ∧
      0 ≤ bestConstant p - max (1/(p-1)) G ∧
      bestConstant p - max (1/(p-1)) G ≤
        (Acoeff p * (1+barrierB p) * (p/(p-1))^p /
          (∑ i ∈ range N, 1 / (i+1 : ℝ)))^p⁻¹ +
        p/(p-1) * (N:ℝ)^p⁻¹ / m + (((N:ℝ)/L)^(p-1)/(p-1))^p⁻¹ := by
  obtain ⟨G,hG,hlo,hhi⟩ := gridMax51 hp hq hn hm hl
  obtain ⟨hr,ha,hb⟩ := approximation11 hp hq N hn
  have h0 : 0 < p := by linarith
  have hi : 0 ≤ p⁻¹ := by positivity
  have hm0 : 0 ≤ M p := by unfold M; exact one_div_nonneg.mpr (by linarith)
  have hm1 := Real.rpow_nonneg hm0 p
  have hr0 := hr.1.1
  let K := max (M p ^ p) (sInf (restricted11 p N))
  have hk : 0 ≤ K := le_max_of_le_left hm1
  have eq : K^p⁻¹ = max (M p) ((sInf (restricted11 p N))^p⁻¹) := by
    unfold K
    conv_rhs => lhs; rw [← Real.rpow_rpow_inv hm0 h0.ne']
    rcases le_total (M p ^ p) (sInf (restricted11 p N)) with h|h
    · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow hm1 h hi)]
    · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow hr0 h hi)]
  have a := Real.rpow_le_rpow hk (sub_nonneg.mp ha) hi
  have b := Real.rpow_add_le_add_rpow hk ha hi (inv_le_one_of_one_le₀ hp.le)
  rw [show K + (bestPower p - max (M p ^ p) (sInf (restricted11 p N))) = bestPower p by unfold K; ring] at b
  rw [eq] at a b
  have c := Real.rpow_le_rpow ha hb hi
  refine ⟨G,hG,sub_nonneg.mpr ((max_le_max le_rfl (sub_nonneg.mp hlo)).trans a),?_⟩
  unfold bestConstant
  change bestPower p ^ p⁻¹ - max (M p) G ≤ _
  have j := le_max_left (M p) G
  have k := le_max_right (M p) G
  rcases le_total (M p) ((sInf (restricted11 p N))^p⁻¹) with h|h
  · rw [max_eq_right h] at b
    linarith only [b,c,hhi,k]
  · rw [max_eq_left h] at b
    linarith only [b,c,j,hlo,hhi]

end
end ArithmeticMeans
open ArithmeticMeans
#print axioms unit51
#print axioms mesh51
#print axioms step51
#print axioms zetaTail51
#print axioms truncate51
#print axioms nodesFinite51
#print axioms normalizedMax51
#print axioms gridMax51
#print axioms certifiedApproximation51
