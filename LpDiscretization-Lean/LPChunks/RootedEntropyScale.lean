import LPChunks.RootedRefinedColumns

open scoped BigOperators

namespace PTHeight
open PTGraphs Finset
variable {n : ℕ}

/-- All unprocessed degrees at the entry of layer j are bounded by
that layer's degree. This is the quantitative address bound used in
the manuscript's rooted count. -/
theorem reverse_entry_cap_le (hn : 0 < n) (N D : Fin n → ℕ)
    (B : ℝ) (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (j : Fin n) :
    reverseMergeCap hn N D B (n-1-j.val) ≤ D j + ⌈B⌉₊ + (∑ t, N t)*D j := by
  classical
  let idx := reverseColumnIndex hn
  let k := n-1-j.val
  let T := (range n).filter (fun r => k ≤ r)
  have heq : idx k = j := by
    apply Fin.ext
    dsimp [idx,k,reverseColumnIndex]
    omega
  have hsum : (∑ r ∈ range n, N (idx r)) = ∑ t : Fin n, N t := by
    let f : ℕ → ℕ := fun r => if hr : r < n then N ⟨r,hr⟩ else 0
    calc
      _ = ∑ r ∈ range n, f (n-1-r) := by
        apply sum_congr rfl
        intro r hr
        have hlt : n-1-r < n := by omega
        simp [f,idx,reverseColumnIndex,hlt]
      _ = ∑ r ∈ range n, f r := by rw [sum_range_reflect]
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range f]
        apply sum_congr rfl
        intro t _
        simp [f,t.isLt]
  have hterm (r : ℕ) (hr : r ∈ T) : D (idx r) ≤ D j := by
    apply hD
    have hrk := (mem_filter.mp hr).2
    dsimp [idx,reverseColumnIndex]
    dsimp [k] at hrk
    omega
  have hsum' : (∑ r ∈ T, N (idx r)*D (idx r)) ≤ (∑ t, N t)*D j := by
    calc
      _ ≤ ∑ r ∈ T, N (idx r)*D j :=
        sum_le_sum (fun r hr => Nat.mul_le_mul_left _ (hterm r hr))
      _ ≤ ∑ r ∈ range n, N (idx r)*D j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [← sum_mul,hsum]
  change D (idx k)+⌈B⌉₊+∑ r ∈ T, N (idx r)*D (idx r) ≤ _
  rw [heq]
  exact Nat.add_le_add_left hsum' _

/-- Each refined weight is bounded by the logarithms of the total
list length, its own degree, the retained-moment cap and the
coefficient alphabet. In particular no deepest-layer degree appears. -/
theorem refined_column_weight_log_bound
    (hn : 0 < n) (u B : ℝ) (hu : 0 < u) (N D : Fin n → ℕ)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (j : Fin n) :
    let K := ∑ t, N t
    refinedColumnWeight hn u B N D j ≤
      Real.log 2 + 2*Real.log ((K:ℝ)+1) + Real.log ((D j:ℝ)+1) +
        Real.log ((⌈B⌉₊:ℝ)+1) + Real.log (1+2/u^4) := by
  classical
  intro K
  let A : ℝ := (K:ℝ)+1
  let d : ℝ := (D j:ℝ)+1
  let b : ℝ := (⌈B⌉₊:ℝ)+1
  let q : ℝ := 1+2/u^4
  let C : ℝ := (reverseMergeCap hn N D B (n-1-j.val):ℝ)+1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [show 0 ≤ (K:ℝ) by positivity]
  have hd : 1 ≤ d := by dsimp [d]; linarith only [show 0 ≤ (D j:ℝ) by positivity]
  have hb : 1 ≤ b := by dsimp [b]; linarith only [show 0 ≤ (⌈B⌉₊:ℝ) by positivity]
  have hq : 1 ≤ q := by
    dsimp [q]
    have h : 0 ≤ 2/u^4 := div_nonneg (by norm_num) (pow_nonneg hu.le 4)
    linarith only [h]
  have ha0 : 0 < A := zero_lt_one.trans_le hA
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hc : C ≤ (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ)+1 := by
    have hn' := reverse_entry_cap_le hn N D B hD j
    have hr : (reverseMergeCap hn N D B (n-1-j.val):ℝ) ≤
        (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ) := by exact_mod_cast hn'
    exact add_le_add_right hr 1
  have hdb : 1+(D j:ℝ)+(⌈B⌉₊:ℝ) ≤ d*b := by
    dsimp [d,b]
    nlinarith only [show 0 ≤ (D j:ℝ)*(⌈B⌉₊:ℝ) by positivity]
  have hdB : (D j:ℝ) ≤ d*b := by
    linarith only [hdb,show 0 ≤ (⌈B⌉₊:ℝ) by positivity]
  have hC : C ≤ A*d*b := by
    have hprod := mul_le_mul_of_nonneg_left hdB (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    calc
      C ≤ (D j:ℝ)+(⌈B⌉₊:ℝ)+(K:ℝ)*(D j:ℝ)+1 := hc
      _ ≤ d*b+(K:ℝ)*(d*b) := by linarith only [hprod,hdb]
      _ = A*d*b := by dsimp [A]; ring
  have h1db : 1 ≤ A*d*b := by
    have h1 : 1 ≤ A*d := by
      simpa only [one_mul] using (mul_le_mul hA hd zero_le_one (zero_le_one.trans hA))
    simpa only [one_mul] using (mul_le_mul h1 hb zero_le_one (zero_le_one.trans h1))
  have hcharge : 2*(1+(K:ℝ)*C) ≤ 2*(A*(A*d*b)) := by
    have hprod := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ 1+(K:ℝ)*(A*d*b) := add_le_add_left hprod _
      _ ≤ A*d*b+(K:ℝ)*(A*d*b) := add_le_add_right h1db _
      _ = _ := by dsimp [A]; ring
  have hlog : Real.log (2*(A*(A*d*b))) =
      Real.log 2+2*Real.log A+Real.log d+Real.log b := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero ha0.ne' (mul_ne_zero (mul_ne_zero ha0.ne' hd0.ne') hb0.ne'))]
    rw [Real.log_mul ha0.ne' (mul_ne_zero (mul_ne_zero ha0.ne' hd0.ne') hb0.ne')]
    rw [Real.log_mul (mul_ne_zero ha0.ne' hd0.ne') hb0.ne',Real.log_mul ha0.ne' hd0.ne']
    ring
  have hchargeLog : Real.log (2*(1+(K:ℝ)*C)) ≤
      Real.log 2+2*Real.log A+Real.log d+Real.log b := by
    rw [← hlog]
    exact Real.log_le_log (by dsimp [C]; positivity) hcharge
  have hqprod : max 1 ((D j:ℝ)*q) ≤ d*q := by
    apply max_le
    · calc
        (1:ℝ) = 1*1 := by ring
        _ ≤ d*q := mul_le_mul hd hq zero_le_one (zero_le_one.trans hd)
    · exact mul_le_mul_of_nonneg_right (by dsimp [d]; linarith) hq0.le
  have halpha : Real.log (max 1 ((D j:ℝ)*q)) ≤ Real.log d+Real.log q := by
    rw [← Real.log_mul hd0.ne' hq0.ne']
    exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hqprod
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlA := Real.log_nonneg hA
  have hlb := Real.log_nonneg hb
  have hlq := Real.log_nonneg hq
  change max (Real.log (max 1 ((D j:ℝ)*q))) (Real.log (2*(1+(K:ℝ)*C))) ≤
    Real.log 2+2*Real.log A+Real.log d+Real.log b+Real.log q
  exact max_le (by linarith only [halpha,hl2,hlA,hlb]) (by linarith only [hchargeLog,hlq])

theorem rooted_layer_weight_formula {J : Type*} (W : J → ℝ) (m : ℕ) (j : J) :
    rootedLayerWeight W m j = (2:ℝ)^m*W j := by
  induction m with
  | zero => simp [rootedLayerWeight]
  | succ m ih =>
    simp only [rootedLayerWeight,Pi.smul_apply,smul_eq_mul,two_nsmul,ih,pow_succ]; ring

/-- Scalar form of eq:entropy. Write X=u^{-a}, U=u^{-2}, H=log(2+W)
(up to fixed multiplicative constants). The decreasing length factor
X^{-2j} cancels the increasing degree factor X^{j+1}. -/
theorem layer_entropy_scale_bound (N : Fin n → ℕ) (L : Fin n → ℝ)
    (X U H A C : ℝ) (hX : 1 ≤ X) (hU : 0 ≤ U) (hH : 1 ≤ H)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : ∀ j, (N j:ℝ) ≤ A*U/X^(2*j.val))
    (hL : ∀ j, L j ≤ C*X^(j.val+1)*(H+X)) (hL0 : ∀ j, 0 ≤ L j) :
    (∑ j, (N j:ℝ)*L j) ≤ 2*(n:ℝ)*A*C*U*X^2*H := by
  classical
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hHX : H+X ≤ 2*X*H := by
    have h1 : H ≤ X*H := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hX hH0
    have h2 : X ≤ X*H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH hX0.le
    linarith
  have hp (j : ℕ) : 1 ≤ X^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      simpa only [one_mul] using (mul_le_mul ih hX zero_le_one (zero_le_one.trans ih))
  have hratio (j : ℕ) : X^(j+1)/X^(2*j) ≤ X := by
    apply (div_le_iff₀ (pow_pos hX0 _)).2
    rw [pow_succ,two_mul,pow_add]
    have h := mul_le_mul_of_nonneg_left (hp j) (pow_nonneg hX0.le j)
    nlinarith only [mul_le_mul_of_nonneg_left h hX0.le]
  have hterm (j : Fin n) : (N j:ℝ)*L j ≤ 2*A*C*U*X^2*H := by
    have hx : 0 ≤ A*U/X^(2*j.val) := by positivity
    calc
      _ ≤ (A*U/X^(2*j.val))*(C*X^(j.val+1)*(H+X)) :=
        mul_le_mul (hN j) (hL j) (hL0 j) hx
      _ = A*C*U*(X^(j.val+1)/X^(2*j.val))*(H+X) := by ring
      _ ≤ A*C*U*X*(H+X) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hratio j.val) (by positivity)) (by positivity)
      _ ≤ A*C*U*X*(2*X*H) := mul_le_mul_of_nonneg_left hHX (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j : Fin n, (2*A*C*U*X^2*H) := sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp [sum_const,nsmul_eq_mul]; ring

/-- Taking logarithms after the integer ceiling and prefix sum does
not introduce a factor equal to the largest degree of a later layer. -/
theorem prefix_degree_log_bound (g : Fin n → ℝ) (j : Fin n)
    (B r : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r)
    (hg0 : ∀ t : Fin n, t.val ≤ j.val → 0 ≤ g t)
    (hg : ∀ t : Fin n, t.val ≤ j.val → g t ≤ 1+B^r) :
    let D := ∑ t : Fin n, if t.val ≤ j.val then ⌈g t⌉₊ else 0
    Real.log ((D:ℝ)+1) ≤ Real.log (3*(n:ℝ)+1)+r*Real.log B := by
  classical
  intro D
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hP : 1 ≤ B^r := by
    calc
      (1:ℝ) = (1:ℝ)^r := (Real.one_rpow r).symm
      _ ≤ B^r := Real.rpow_le_rpow zero_le_one hB hr
  have hD : (D:ℝ) ≤ (n:ℝ)*(2+B^r) := by
    calc
      _ = ∑ t : Fin n, ((if t.val ≤ j.val then ⌈g t⌉₊ else 0 : ℕ):ℝ) := by
        dsimp [D]
        rw [Nat.cast_sum]
      _ ≤ ∑ _t : Fin n, (2+B^r) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t.val ≤ j.val
        · rw [if_pos ht]
          exact (Nat.ceil_lt_add_one (hg0 t ht)).le.trans
            (by linarith only [hg t ht])
        · simp only [if_neg ht,Nat.cast_zero]
          positivity
      _ = _ := by simp [sum_const,nsmul_eq_mul]; ring
  have hd : (D:ℝ)+1 ≤ (3*(n:ℝ)+1)*B^r := by
    calc
      _ ≤ (n:ℝ)*(2+B^r)+1 := add_le_add_right hD 1
      _ = (n:ℝ)*B^r+(2*(n:ℝ)+1)*1 := by ring
      _ ≤ (n:ℝ)*B^r+(2*(n:ℝ)+1)*B^r :=
        add_le_add_left (mul_le_mul_of_nonneg_left hP (by positivity)) _
      _ = _ := by ring
  calc
    _ ≤ Real.log ((3*(n:ℝ)+1)*B^r) := Real.log_le_log (by positivity) hd
    _ = _ := by
      rw [Real.log_mul (by positivity : (3*(n:ℝ)+1) ≠ 0)
        (Real.rpow_pos_of_pos hB0 r).ne',Real.log_rpow hB0]

/-- Uniform scalar majorant of the stage multiplier when the layer
radius is at most one. -/
noncomputable def stageUniformFactor (J : ℕ) (ω u : ℝ) : ℝ :=
  40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*max 2 (1/(4*u)))

noncomputable def stageGrowthFactor (J : ℕ) (ω u : ℝ) : ℝ :=
  1+4*stageUniformFactor J ω u/u+stageUniformFactor J ω u/u^2

/-- Explicit logarithmic growth majorant of the successive moment bounds.
The base entering a degree at stage t is at most R times T^(t+1). -/
theorem localized_stage_growth_bound (J : ℕ) (a u ω R : ℝ)
    (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < ω)
    (hR : 1 ≤ R) :
    let T := stageGrowthFactor J ω u
    1 ≤ T ∧
    (∀ t : ℕ,
      0 ≤ stageBudget J ω u (layerRadius a u t) (layerMoment J a u ω R t)/u^2 ∧
      stageBudget J ω u (layerRadius a u t) (layerMoment J a u ω R t)/u^2
        ≤ R*T^(t+1)) := by
  intro T
  let A := stageUniformFactor J ω u
  let Z := layerMoment J a u ω R
  have hA : 0 ≤ A := by unfold A stageUniformFactor; positivity
  have hA1 : 0 ≤ 4*A/u := by positivity
  have hA2 : 0 ≤ A/u^2 := by positivity
  have hT : 1 ≤ T := by
    change 1 ≤ 1+4*A/u+A/u^2
    linarith only [hA1,hA2]
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hTA : 4*A/u ≤ T := by
    change 4*A/u ≤ 1+4*A/u+A/u^2
    linarith only [hA2]
  have hTB : A/u^2 ≤ T := by
    change A/u^2 ≤ 1+4*A/u+A/u^2
    linarith only [hA1]
  have hstage (t : ℕ) (z : ℝ) (hz : 0 ≤ z) :
      0 ≤ stageBudget J ω u (layerRadius a u t) z ∧
      stageBudget J ω u (layerRadius a u t) z ≤ A*z := by
    have hs0 : 0 ≤ layerRadius a u t := Real.rpow_nonneg hu.le _
    have hs1 : layerRadius a u t ≤ 1 :=
      Real.rpow_le_one hu.le hu1 (by positivity)
    have hs2 : (layerRadius a u t)^2 ≤ 1 := by
      nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1),hs1]
    have hmax : max 2 ((layerRadius a u t)^2/(4*u)) ≤ max 2 (1/(4*u)) :=
      max_le_max le_rfl (div_le_div_of_nonneg_right hs2 (by positivity))
    constructor
    · unfold stageBudget; positivity
    · unfold stageBudget A stageUniformFactor
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmax (by positivity))
          (by positivity)) hz
  have hZ (t : ℕ) : 0 ≤ Z t ∧ Z t ≤ R*T^t := by
    induction t with
    | zero =>
      change 0 ≤ R ∧ R ≤ R*T^0
      exact ⟨zero_le_one.trans hR,by simp⟩
    | succ t ih =>
      have hP := hstage t (Z t) ih.1
      change 0 ≤ 4*stageBudget J ω u (layerRadius a u t) (Z t)/u ∧
        4*stageBudget J ω u (layerRadius a u t) (Z t)/u ≤ R*T^(t+1)
      refine ⟨div_nonneg (mul_nonneg (by norm_num) hP.1) hu.le,?_⟩
      calc
        _ ≤ 4*(A*Z t)/u := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP.2 (by norm_num)) hu.le
        _ = (4*A/u)*Z t := by ring
        _ ≤ T*(R*T^t) := mul_le_mul hTA ih.2 ih.1 hT0
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hT,?_⟩
  intro t
  have hP := hstage t (Z t) (hZ t).1
  refine ⟨div_nonneg hP.1 (sq_nonneg u),?_⟩
  calc
    _ ≤ (A*Z t)/u^2 := div_le_div_of_nonneg_right hP.2 (sq_nonneg u)
    _ = (A/u^2)*Z t := by ring
    _ ≤ T*(R*T^t) := mul_le_mul hTB (hZ t).2 (hZ t).1 hT0
    _ = _ := by rw [pow_succ]; ring

/-- Quantitative degree estimate for precisely the prefix envelopes used
in the refined simultaneous dictionaries. This retains the stage exponent
(16J)^j; no shallow layer is charged the exponent of a later one. -/
theorem localized_degree_prefix_log_bound (J : ℕ) (a u ω R p : ℝ)
    (hJ : 0 < J) (ha : 0 < a) (hu : 0 < u) (hu1 : u ≤ 1)
    (hw : 0 < ω) (hR : 1 ≤ R) (hp : 0 ≤ p) (j : Fin n) :
    let T := stageGrowthFactor J ω u
    let g := fun t : Fin n =>
      1+(stageBudget J ω u (layerRadius a u t.val) (layerMoment J a u ω R t.val)/u^2)^
        (8*((16*(J:ℝ))^t.val*p)*(J:ℝ))
    let D := ∑ t : Fin n, if t.val ≤ j.val then ⌈g t⌉₊ else 0
    let r := 8*((16*(J:ℝ))^j.val*p)*(J:ℝ)
    Real.log ((D:ℝ)+1) ≤ Real.log (3*(n:ℝ)+1)+
      r*(Real.log R+((j.val:ℝ)+1)*Real.log T) := by
  classical
  intro T g D r
  let B := R*T^(j.val+1)
  obtain ⟨hT,hgrowth⟩ := localized_stage_growth_bound J a u ω R ha hu hu1 hw hR
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hJ1 : (1:ℝ) ≤ (J:ℝ) := by exact_mod_cast hJ
  have hbase : (1:ℝ) ≤ 16*(J:ℝ) := by linarith only [hJ1]
  have hB : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hT)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hg0 (t : Fin n) (_ht : t.val ≤ j.val) : 0 ≤ g t := by
    change 0 ≤ 1+(stageBudget J ω u (layerRadius a u t.val)
      (layerMoment J a u ω R t.val)/u^2)^(8*((16*(J:ℝ))^t.val*p)*(J:ℝ))
    exact add_nonneg zero_le_one (Real.rpow_nonneg (hgrowth t.val).1 _)
  have hg (t : Fin n) (ht : t.val ≤ j.val) : g t ≤ 1+B^r := by
    have hb : stageBudget J ω u (layerRadius a u t.val)
        (layerMoment J a u ω R t.val)/u^2 ≤ B :=
      (hgrowth t.val).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hT (Nat.succ_le_succ ht)) (zero_le_one.trans hR))
    have he : 8*((16*(J:ℝ))^t.val*p)*(J:ℝ) ≤ r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase ht) hp)
          (by norm_num)) (Nat.cast_nonneg J)
    change 1+(stageBudget J ω u (layerRadius a u t.val)
      (layerMoment J a u ω R t.val)/u^2)^(8*((16*(J:ℝ))^t.val*p)*(J:ℝ)) ≤ 1+B^r
    exact add_le_add_left ((Real.rpow_le_rpow (hgrowth t.val).1 hb (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hB he)) 1
  have h := prefix_degree_log_bound g j B r hB hr hg0 hg
  have hlog : Real.log B = Real.log R+((j.val:ℝ)+1)*Real.log T := by
    unfold B
    rw [Real.log_mul (zero_lt_one.trans_le hR).ne' (pow_pos hT0 _).ne',
      Real.log_pow]
    push_cast; ring
  change Real.log ((D:ℝ)+1) ≤ _
  rw [← hlog]
  exact h

/-- The logarithmic charge of an actual profile, with the exact
rooted multiplier. This is the scalar quantity entering the squared
threshold budget; no count of dictionary vectors is needed. -/
theorem refined_column_profile_log_bound
    (hn : 0 < n) (u B : ℝ) (hu : 0 < u) (N D : Fin n → ℕ)
    (hD : ∀ i j, i.val ≤ j.val → D i ≤ D j) (m : ℕ) (ν : Fin n → ℕ) :
    let K := ∑ t, N t
    layerCost (rootedLayerWeight (refinedColumnWeight hn u B N D) m) ν ≤
      (2:ℝ)^m * ∑ j, (ν j:ℝ) *
        (Real.log 2 + 2*Real.log ((K:ℝ)+1) + Real.log ((D j:ℝ)+1) +
          Real.log ((⌈B⌉₊:ℝ)+1) + Real.log (1+2/u^4)) := by
  classical
  intro K
  unfold layerCost
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [rooted_layer_weight_formula]
  calc
    _ = (2:ℝ)^m * ((ν j:ℝ)*refinedColumnWeight hn u B N D j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (refined_column_weight_log_bound hn u B hu N D hD j)
        (Nat.cast_nonneg (ν j))) (by positivity)

#print axioms refined_column_profile_log_bound

#print axioms prefix_degree_log_bound
#print axioms localized_stage_growth_bound
#print axioms localized_degree_prefix_log_bound

#print axioms reverse_entry_cap_le
#print axioms refined_column_weight_log_bound
#print axioms rooted_layer_weight_formula
#print axioms layer_entropy_scale_bound

end PTHeight

