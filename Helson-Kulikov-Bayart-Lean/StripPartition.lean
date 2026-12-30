import StripSplit
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

theorem strip_below {f : ℝ → ℝ → ℝ} (cf : Continuous f.uncurry)
    {m l u t : ℝ} (hl : l ≤ u) (h : ∀ x ∈ Icc l u, f m x < t) :
    ∀ᶠ s in 𝓝[<] t, ∀ x ∈ Icc l u, f m x ≤ s := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl)
    (strip_section cf m).continuousOn
  filter_upwards [Ioo_mem_nhdsLT (h x hx)] with s hs
  exact fun _ hy => (hm hy).trans hs.1.le

/-- Gaps at level t separate points at the higher level T by a uniform distance. -/
theorem strip_partition {C D l u t T : ℝ} (hC : 0 < C) (ht : 0 < t) (htT : t < T)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (ends : ∀ y ∈ Ioo C D, f y l ≤ 0 ∧ f y u ≤ 0)
    (base : ∀ x ∈ Icc l u, f C x ≤ 0) (top : ∀ x ∈ Icc l u, f D x ≤ 0) :
    ∀ᶠ s in 𝓝[<] t, 2*√π*isoTarget (halfMass (halfLevel (stripBox C D l u) f T)) ≤
      stripCost C D l u f g v s t T := by
  have hkR : IsCompact (stripBox C D l u) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hkR.uniformContinuousOn_of_continuous cf.continuousOn) (T-t) (sub_pos.mpr htT)
  obtain ⟨n,hn⟩ := exists_nat_gt ((D-C)/δ)
  suffices H : ∀ (n : ℕ) (c d : ℝ), C ≤ c → d ≤ D → d-c < n*δ →
      (∀ᶠ s in 𝓝[<] t, ∀ x ∈ Icc l u, f c x ≤ s) →
      (∀ᶠ s in 𝓝[<] t, ∀ x ∈ Icc l u, f d x ≤ s) →
      ∀ᶠ s in 𝓝[<] t, 2*√π*isoTarget (halfMass (halfLevel (stripBox c d l u) f T)) ≤
        stripCost c d l u f g v s t T by
    apply H n C D le_rfl le_rfl ((div_lt_iff₀ hδ).mp hn)
    · filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact fun x hx => (base x hx).trans hs.1.le
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact fun x hx => (top x hx).trans hs.1.le
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro c d hCc hdD hw lo hi
    have hc := hC.trans_le hCc
    let K := halfLevel (stripBox c d l u) f T
    have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_Ici.preimage cf)
    by_cases hz : halfMass K = 0
    · filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      change 2*√π*isoTarget (halfMass K) ≤ _
      rw [hz]
      simpa [isoTarget] using (strip_cost_pos (d := d) (l := l) (u := u) (g := g)
        (v := v) (T := T) hc cf hs.2)
    have ne : K.Nonempty := by
      by_contra he
      exact hz (strip_flat (a := 0) fun z h => (he ⟨z,h⟩).elim)
    obtain ⟨⟨a,p⟩,ha,hmin⟩ := hk.exists_isMinOn ne continuous_fst.continuousOn
    obtain ⟨⟨b,q⟩,hb,hmax⟩ := hk.exists_isMaxOn ne continuous_fst.continuousOn
    have hab : a < b := by
      by_contra! h
      exact hz (strip_flat (a := a) fun z he => le_antisymm ((hmax he).trans h) (hmin he))
    have hca : c ≤ a := ha.1.1.1
    have hbd : b ≤ d := hb.1.1.2
    have hs : K ⊆ stripBox a b l u := fun z he => ⟨⟨hmin he,hmax he⟩,he.1.2⟩
    by_cases hit : ∀ y ∈ Ioo a b, ∃ x ∈ Icc l u, t ≤ f y x
    · filter_upwards [Ioo_mem_nhdsLT ht,lo,hi] with s hr h1 h2
      refine strip_inner hk hc hca hab hbd hs ha cf cg cv dx dy hr.2 hit ?_ h1 h2
        (fun z he => htT.le.trans he.2) ?_
      · intro y hy
        have e := ends y ⟨(hCc.trans hca).trans_lt hy.1,hy.2.trans_le (hbd.trans hdD)⟩
        exact ⟨e.1.trans hr.1.le,e.2.trans hr.1.le⟩
      exact fun z he h => lt_of_not_ge fun h' => (not_le.mpr h)
        (hmax (show z ∈ K from ⟨he,h'⟩))
    push_neg at hit
    obtain ⟨m,hm,gap⟩ := hit
    have hcm := hca.trans hm.1.le
    have hmd := hm.2.le.trans hbd
    have mid := strip_below cf (ha.1.2.1.trans ha.1.2.2) gap
    have sep (y x : ℝ) (he : (y,x) ∈ K) : δ ≤ |y-m| := by
      by_contra! e
      have hx : x ∈ Icc l u := he.1.2
      have w := hu (y,x) ⟨⟨hCc.trans he.1.1.1,he.1.1.2.trans hdD⟩,hx⟩
        (m,x) ⟨⟨hCc.trans hcm,hmd.trans hdD⟩,hx⟩ (by
          simpa [Prod.dist_eq,Real.dist_eq,hδ] using e)
      rw [Real.dist_eq] at w
      have j : f y x - f m x < T-t := (le_abs_self _).trans_lt w
      linarith only [j,gap x hx,show T ≤ f y x from he.2]
    have ha' := sep a p ha
    have hb' := sep b q hb
    rw [abs_of_neg (sub_neg.mpr hm.1)] at ha'
    rw [abs_of_pos (sub_pos.mpr hm.2)] at hb'
    have np : 0 < N := by
      by_contra! hn'
      rw [Nat.eq_zero_of_le_zero hn',Nat.cast_zero,zero_mul] at hw
      linarith
    have step := ih (N-1) (Nat.sub_lt np Nat.one_pos)
    rw [Nat.cast_sub np,Nat.cast_one] at step
    have L := step c m hCc (hmd.trans hdD) (by nlinarith) lo mid
    have R := step m d (hCc.trans hcm) hdD (by nlinarith) mid hi
    filter_upwards [L,R] with s hL hR
    exact strip_join hc hcm hmd cf cg cv hL hR

#print axioms strip_partition
end Helson
