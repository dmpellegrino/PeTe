import RosWeightedRankValue
open Finset
namespace RosWeighted
set_option maxHeartbeats 400000
noncomputable section

variable {M J : ℕ} {l : Fin J → ℕ}

def truncPower (p a : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ)
    (j : Fin J) (x : Fin (l j)) : ℝ :=
  if a ≤ g j x then (g j x)^p else 0

def powerTargets (p a t : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ)
    (j : Fin J) : Finset (Fin (l j)) :=
  univ.filter fun x => t ≤ truncPower p a g j x

def powerMoment (p : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ) : ℝ :=
  ∑ j, (∑ x, (g j x)^p)/(l j:ℝ)

theorem truncPower_nonneg (p a : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ)
    (hg : ∀ j x, 0 ≤ g j x) (j : Fin J) (x : Fin (l j)) :
    0 ≤ truncPower p a g j x := by
  unfold truncPower
  split
  · exact Real.rpow_nonneg (hg j x) _
  · exact le_rfl

theorem truncPower_le (p a : ℝ) (g : (j : Fin J) → Fin (l j) → ℝ)
    (hg : ∀ j x, 0 ≤ g j x) (j : Fin J) (x : Fin (l j)) :
    truncPower p a g j x ≤ (g j x)^p := by
  unfold truncPower
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (hg j x) _

theorem powerTargets_density (p a t : ℝ) (ha : 0 < a) (ht : 0 < t)
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x) :
    targetDensity (powerTargets p a t g) ≤ powerMoment 2 g / a^2 := by
  have ha2 : 0 < a^2 := by positivity
  rw [targetDensity,powerMoment,Finset.sum_div]
  apply sum_le_sum
  intro j hj
  have hcount : ((powerTargets p a t g j).card:ℝ)*a^2 ≤ ∑ x, (g j x)^2 := by
    calc
      _ = ∑ x ∈ powerTargets p a t g j, a^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ powerTargets p a t g j, (g j x)^2 := by
        apply sum_le_sum
        intro x hx
        have h := (mem_filter.mp hx).2
        have hax : a ≤ g j x := by
          by_contra! hn
          rw [truncPower,if_neg (not_le.mpr hn)] at h
          linarith
        gcongr
      _ ≤ ∑ x, (g j x)^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  apply (le_div_iff₀ ha2).2
  rw [div_mul_eq_mul_div]
  simpa only [Real.rpow_two] using div_le_div_of_nonneg_right hcount (Nat.cast_nonneg (l j))

theorem weightedTail_sigma (v : (j : Fin J) → Fin (l j) → ℝ)
    (w : Fin J → ℝ) (t : ℝ) (ht : 0 < t) :
    weightedTail (fun z : Sigma (fun j => Fin (l j)) => w z.1)
      (fun z => v z.1 z.2) t =
      ∑ j, ((univ.filter fun x => t ≤ v j x).card : ℝ)*w j := by
  rw [weightedTail,Fintype.sum_sigma]
  apply sum_congr rfl
  intro j hj
  simp_rw [Set.indicator,Set.mem_Ioc,ht,true_and]
  rw [← sum_filter,sum_const,nsmul_eq_mul]

/-- Moment of a truncated order statistic from a uniform incidence inequality.
This is the integrated large-entry estimate in V48, before summing ranks. -/
theorem large_rank_weighted (p a d C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (k : ℕ) (hk : 0 < k)
    (hV : powerMoment 2 g/a^2 ≤ (2*(k:ℝ))^(1-d))
    (hinc : ∀ A : (j : Fin J) → Finset (Fin (l j)),
      targetDensity A ≤ (2*(k:ℝ))^(1-d) →
      ((univ.filter fun s : Fin M => 2*k ≤
        (univ.filter fun j => q j s ∈ A j).card).card : ℝ) ≤
        C*((M:ℝ)*targetDensity A/(2*(k:ℝ))^(p+1) +
          (targetSize (tailTarget k A):ℝ)/(2*(k:ℝ)))) :
    (∑ s : Fin M, rankValue (fun j => truncPower p a g j (q j s)) (2*k)) ≤
      (∑ z : Sigma (fun j : Fin J => Fin (l j)),
        (C*M/(2*(k:ℝ))^(p+1)/(l z.1:ℝ))*truncPower p a g z.1 z.2) +
      (∑ z : Sigma (fun j : Fin J => Fin (l j)),
        (if z.1.val < k then 0 else C/(2*(k:ℝ)))*truncPower p a g z.1 z.2) := by
  classical
  let r : ℝ := 2*(k:ℝ)
  let y : Fin M → ℝ := fun s => rankValue (fun j => truncPower p a g j (q j s)) (2*k)
  let v : Sigma (fun j : Fin J => Fin (l j)) → ℝ := fun z => truncPower p a g z.1 z.2
  let w1 : Fin J → ℝ := fun j => C*M/r^(p+1)/(l j:ℝ)
  let w2 : Fin J → ℝ := fun j => if j.val < k then 0 else C/r
  have hr : 0 < r := by dsimp [r]; positivity
  have hrp : 0 < r^(p+1) := Real.rpow_pos_of_pos hr _
  have h1 : ∀ j, 0 ≤ w1 j := by intro j; dsimp [w1]; positivity
  have h2 : ∀ j, 0 ≤ w2 j := by intro j; dsimp [w2]; split <;> positivity
  have htail (t : ℝ) (ht : 0 < t) : weightedTail (fun _ => 1) y t ≤
      weightedTail (fun z => w1 z.1) v t + weightedTail (fun z => w2 z.1) v t := by
    let A := powerTargets p a t g
    have hA := (powerTargets_density p a t ha ht g hg).trans hV
    have hinc' := hinc A hA
    have hsub : (univ.filter fun s => t ≤ y s) ⊆
        univ.filter (fun s : Fin M => 2*k ≤ (univ.filter fun j => q j s ∈ A j).card) := by
      intro s hs
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simpa only [A,powerTargets,mem_filter,mem_univ,true_and] using
        rankValue_hit (fun j => truncPower p a g j (q j s)) (2*k) t ht (mem_filter.mp hs).2
    have hc : ((univ.filter fun s => t ≤ y s).card:ℝ) ≤
        (univ.filter (fun s : Fin M => 2*k ≤ (univ.filter fun j => q j s ∈ A j).card)).card := by
      exact_mod_cast card_le_card hsub
    have hw1 := weightedTail_sigma (l:=l) (fun j x => truncPower p a g j x) w1 t ht
    have hw2 := weightedTail_sigma (l:=l) (fun j x => truncPower p a g j x) w2 t ht
    change weightedTail (fun _ : Fin M => 1) y t ≤
      weightedTail (fun z : Sigma (fun j : Fin J => Fin (l j)) => w1 z.1) (fun z => truncPower p a g z.1 z.2) t +
      weightedTail (fun z : Sigma (fun j : Fin J => Fin (l j)) => w2 z.1) (fun z => truncPower p a g z.1 z.2) t
    rw [weightedTail_eq_filter _ _ _ ht, sum_const,nsmul_eq_mul,mul_one,hw1,hw2]
    change _ ≤ (∑ j, ((A j).card:ℝ)*w1 j) + ∑ j, ((A j).card:ℝ)*w2 j
    refine (hc.trans hinc').trans_eq ?_
    change C*((M:ℝ)*targetDensity A/r^(p+1) + (targetSize (tailTarget k A):ℝ)/r) = _
    rw [mul_add,targetDensity,targetSize,Nat.cast_sum]
    congr 1
    · simp_rw [mul_sum, sum_div, mul_sum]
      apply sum_congr rfl
      intro j hj
      dsimp [w1]
      ring
    · simp_rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro j hj
      by_cases hjk : j.val < k <;> simp [tailTarget,w2,hjk] <;> ring
  have h := layercake_compare (I:=Fin M) (A:=Sigma (fun j : Fin J => Fin (l j)))
    (B:=Sigma (fun j : Fin J => Fin (l j))) (fun _ => 1) y
    (fun z => w1 z.1) v (fun z => w2 z.1) v
    (fun s => rankValue_nonneg _ _) (fun z => truncPower_nonneg p a g hg _ _)
    (fun z => truncPower_nonneg p a g hg _ _) htail
  simpa only [one_mul] using h

#print axioms large_rank_weighted
end
end RosWeighted
