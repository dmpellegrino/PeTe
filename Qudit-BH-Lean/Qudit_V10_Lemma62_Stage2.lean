/- Bridge between tensor parity and site-wise word cancellation for
   arbitrary finite block partitions. The alphabet is padded to ν × Fin m,
   and invalid words are excluded by coefficient support. -/
import Qudit_V10_Lean_Audit
import Qudit_V10_Lemma62
import Qudit_V10_TraceBridge
import Qudit_V10_Lemma62_Integrated

open scoped BigOperators
namespace QuditBlockTrace
open QuditAudit QuditFourth
noncomputable section
open Classical
local instance (p : Prop) : Decidable p := Classical.propDecidable p

-- The word type from the moment proof is indexed by ordinary positions.
def atPos {α : Type*} : (r : ℕ) → Words α r → Fin r → α
  | 0, _, i => Fin.elim0 i
  | n+1, w, i => Fin.cases w.1 (atPos n w.2) i

@[simp] theorem atPos_zero {α : Type*} {r : ℕ} (w : Words α (r+1)) :
    atPos (r+1) w 0 = w.1 := rfl

@[simp] theorem atPos_succ {α : Type*} {r : ℕ} (w : Words α (r+1)) (i : Fin r) :
    atPos (r+1) w i.succ = atPos r w.2 i := rfl

theorem atPos_injective {α : Type*} (r : ℕ) :
    Function.Injective (atPos (α:=α) r) := by
  induction r with
  | zero =>
    intro w z h
    exact Subsingleton.elim (α := PUnit) w z
  | succ r ih =>
    intro w z h
    have hz := congrFun h 0
    have ht : atPos r w.2 = atPos r z.2 := by
      funext i
      exact congrFun h i.succ
    exact Prod.ext hz (ih ht)

def atQuad {α : Type*} (r : ℕ) (q : QuditFourth.Quad (Words α r)) (i : Fin r) : QuditFourth.Quad α :=
    (atPos r q.1 i, atPos r q.2.1 i, atPos r q.2.2.1 i, atPos r q.2.2.2 i)

theorem tensorParity_at {α : Type*} (r : ℕ) (q : QuditFourth.Quad (Words α r)) :
    tensorParity r q ↔ ∀ i x, letterCount (atQuad r q i) x % 2 = 0 := by
  induction r with
  | zero => simp [tensorParity, Fin.isEmpty]
  | succ r ih =>
    rw [tensorParity, ih, Fin.forall_fin_succ]
    rfl

variable {ν : Type*} [Fintype ν] {r m : ℕ}

abbrev Alphabet (ν : Type*) (m : ℕ) := ν × Fin m
abbrev BW (ν : Type*) (m r : ℕ) := Words (Alphabet ν m) r

-- Block assignment b maps each site to its unique block.
def Valid (b : ν → Fin r) (w : BW ν m r) : Prop :=
    ∀ i, b (atPos r w i).1 = i

def siteLetter (b : ν → Fin r) (w : BW ν m r) (v : ν) : Option ℕ :=
    if (atPos r w (b v)).1 = v then some (atPos r w (b v)).2.val else none

def support (b : ν → Fin r) (v : ν) (w : BW ν m r) : Prop :=
    siteLetter b w v ≠ none

def localQuad (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r)) (v : ν) : LocalQuad :=
    ⟨siteLetter b q.1 v, siteLetter b q.2.1 v, siteLetter b q.2.2.1 v, siteLetter b q.2.2.2 v⟩

def allSiteQuads (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r)) : List LocalQuad :=
    (Finset.univ : Finset ν).toList.map (localQuad b q)

theorem localQuad_mem (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r)) (v : ν) :
    localQuad b q v ∈ allSiteQuads b q := by
  unfold allSiteQuads
  exact List.mem_map.mpr ⟨v, by simp, rfl⟩

theorem hit_siteLetter (b : ν → Fin r) (w : BW ν m r) (v : ν) (a : Fin m) :
    hit (siteLetter b w v) a.val = if atPos r w (b v) = (v,a) then 1 else 0 := by
  classical
  unfold siteLetter hit
  by_cases h : (atPos r w (b v)).1 = v
  · simp [h, Prod.ext_iff, Fin.ext_iff]
  · simp [h, Prod.ext_iff]

theorem local_parity_to_tensor (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r))
    (h₁ : Valid b q.1) (h₂ : Valid b q.2.1) (h₃ : Valid b q.2.2.1) (h₄ : Valid b q.2.2.2)
    (hp : ∀ z ∈ allSiteQuads b q, z.parity) : tensorParity r q := by
  rw [tensorParity_at]
  rintro i ⟨v,a⟩
  unfold atQuad letterCount
  simp only [Prod.fst, Prod.snd]
  by_cases hv : b v = i
  · have h := hp _ (localQuad_mem b q v) a.val
    change even4 (siteLetter b q.2.2.2 v) (siteLetter b q.2.2.1 v)
      (siteLetter b q.2.1 v) (siteLetter b q.1 v) a.val at h
    unfold even4 at h
    simp only [hit_siteLetter, hv] at h
    by_cases h1 : atPos r q.1 i = (v,a) <;> by_cases h2 : atPos r q.2.1 i = (v,a) <;>
      by_cases h3 : atPos r q.2.2.1 i = (v,a) <;> by_cases h4 : atPos r q.2.2.2 i = (v,a) <;>
      simp_all
  · have he (w : BW ν m r) (hw : Valid b w) : atPos r w i ≠ (v,a) := by
      intro hi
      have h := hw i
      rw [hi] at h
      exact hv h
    simp [he _ h₁, he _ h₂, he _ h₃, he _ h₄]

theorem tr4_control (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r))
    (h₁ : Valid b q.1) (h₂ : Valid b q.2.1) (h₃ : Valid b q.2.2.1) (h₄ : Valid b q.2.2.2) :
    |traceReal (tensorTrace1 (allSiteQuads b q))| ≤ tensorKernel r q := by
  cases ht : tensorTrace1 (allSiteQuads b q)
  · simp [traceReal, tensorKernel_nonneg]
  · have h := local_parity_to_tensor b q h₁ h₂ h₃ h₄ (tensor_trace1_parity _ ht)
    rw [(tensorKernel_one r q).mpr h]
    simp [traceReal]

theorem common_site_witness (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r))
    (h : ∃ z ∈ allSiteQuads b q, z.common) :
    1 ≤ ∑ v : ν, QuditTraceBridge.onAll (support b) v q := by
  obtain ⟨z,hz,hc⟩ := h
  obtain ⟨v,hv,heq⟩ := List.mem_map.mp hz
  subst z
  have hv1 : QuditTraceBridge.onAll (support b) v q = 1 := by
    unfold QuditTraceBridge.onAll
    exact if_pos hc
  rw [← hv1]
  exact Finset.single_le_sum (f := fun v => QuditTraceBridge.onAll (support b) v q) (fun x hx => by simp only [QuditTraceBridge.onAll]; split <;> norm_num) (Finset.mem_univ v)

theorem trace_difference_control (b : ν → Fin r) (q : QuditFourth.Quad (BW ν m r))
    (h₁ : Valid b q.1) (h₂ : Valid b q.2.1) (h₃ : Valid b q.2.2.1) (h₄ : Valid b q.2.2.2) :
    |traceReal (tensorTrace1 (allSiteQuads b q)) - traceReal (tensorTrace2 (allSiteQuads b q))| ≤
    tensorKernel r q * ∑ v : ν, QuditTraceBridge.onAll (support b) v q := by
  by_cases h : tensorTrace1 (allSiteQuads b q) = tensorTrace2 (allSiteQuads b q)
  · rw [h, sub_self, abs_zero]
    exact mul_nonneg (tensorKernel_nonneg _ _) (Finset.sum_nonneg fun v hv => by
      unfold QuditTraceBridge.onAll; split <;> norm_num)
  · have hp := tensor_difference_parity _ h
    have hc := tensor_difference_common _ h
    rw [(tensorKernel_one r q).mpr (local_parity_to_tensor b q h₁ h₂ h₃ h₄ hp), one_mul]
    have hbound := common_site_witness b q hc
    cases hA : tensorTrace1 (allSiteQuads b q) <;> cases hB : tensorTrace2 (allSiteQuads b q) <;>
      simp_all [traceReal]

#print axioms atPos_injective
#print axioms local_parity_to_tensor
#print axioms tr4_control
#print axioms trace_difference_control


/-- Two reduced letters cancel precisely when they are equal, including
    the option none (inactive site). -/
def vacuum2 (a b : Option ℕ) : Bool :=
    (pushLetter (pushLetter [] a) b).isEmpty

theorem vacuum2_eq_true (a b : Option ℕ) : vacuum2 a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [vacuum2,pushLetter]
  case some.some a b =>
    by_cases h : b = a
    · simp [h]
    · simp [h, Ne.symm h]

theorem siteLetter_injective_valid (b : ν → Fin r) (w z : BW ν m r)
    (hw : Valid b w) (hz : Valid b z)
    (h : ∀ v, siteLetter b w v = siteLetter b z v) : w = z := by
  apply atPos_injective r
  funext i
  let v := (atPos r w i).1
  have hbi : b v = i := hw i
  have h' := h v
  unfold siteLetter at h'
  rw [hbi, if_pos rfl] at h'
  by_cases hv : (atPos r z i).1 = v
  · rw [if_pos hv] at h'
    have ha := Option.some.inj h'
    exact Prod.ext hv.symm (Fin.ext ha)
  · rw [if_neg hv] at h'
    contradiction

def tensorTraceTwo (b : ν → Fin r) (w z : BW ν m r) : Bool :=
    ((Finset.univ : Finset ν).toList).all (fun v => vacuum2 (siteLetter b w v) (siteLetter b z v))

/-- The two-letter site cancellation model gives exact orthonormality
    for the block-valid words. -/
theorem trace_two_orthonormal (b : ν → Fin r) (w z : BW ν m r)
    (hw : Valid b w) (hz : Valid b z) :
    traceReal (tensorTraceTwo b w z) = if w = z then 1 else 0 := by
  by_cases h : w = z
  · subst z
    have ht : tensorTraceTwo b w w = true := by
      apply List.all_eq_true.mpr
      intro v hv
      exact (vacuum2_eq_true _ _).mpr rfl
    simp [ht,traceReal]
  · have ht : tensorTraceTwo b w z = false := by
      cases h' : tensorTraceTwo b w z
      · rfl
      · exfalso
        apply h
        apply siteLetter_injective_valid b w z hw hz
        intro v
        exact (vacuum2_eq_true _ _).mp (List.all_eq_true.mp h' _ (by simp))
    simp [ht,traceReal,h]

#print axioms vacuum2_eq_true
#print axioms trace_two_orthonormal

section PaddedOperators
open QuditTraceBridge
variable {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
variable (τ : A →ₗ[ℝ] ℝ) (b : ν → Fin r)
local notation "W" => BW ν m r

/-- Extend by zero on the words choosing a site in an incorrect block.
    Actual valid words and their coefficients are unchanged. -/
def pad {E : Type*} [Zero E] (f : W → E) (w : W) : E := if Valid b w then f w else 0

theorem pad_valid {E : Type*} [Zero E] (f : W → E) (w : W) (hw : Valid b w) :
    pad b f w = f w := if_pos hw

theorem pad_invalid {E : Type*} [Zero E] (f : W → E) (w : W) (hw : ¬ Valid b w) :
    pad b f w = 0 := if_neg hw

theorem pad_selfadjoint (S : W → A) (hs : ∀ i, Valid b i → star (S i) = S i) :
    ∀ i, star (pad b S i) = pad b S i := by
  intro i
  by_cases hi : Valid b i <;> simp [pad,hi,hs]

/-- Orthonormality for the padded family, including the zero contribution
    of invalid words. Here h2 is precisely the vacuum factorization at 2 letters. -/
theorem padded_trace_orthonormal (S : W → A) (f : W → ℝ)
    (hs : ∀ i, Valid b i → star (S i) = S i)
    (h2 : ∀ i j, Valid b i → Valid b j →
      τ (S i * S j) = traceReal (tensorTraceTwo b i j)) :
    τ (star (series (pad b S) f) * series (pad b S) f) = ∑ i, pad b f i ^ 2 := by
  rw [series_star _ _ (pad_selfadjoint b S hs), trace_two τ]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hv : Valid b i
  · rw [pad_valid b f i hv]
    have hδ : ∀ j, τ (pad b S i * pad b S j) = if i = j then 1 else 0 := by
      intro j
      by_cases hj : Valid b j
      · rw [pad_valid b S i hv, pad_valid b S j hj, h2 i j hv hj, trace_two_orthonormal b i j hv hj]
      · have hne : i ≠ j := fun h => hj (h ▸ hv)
        simp [pad,hj,hne]
    simp [hδ, pow_two]
  · simp [pad,hv]

/-- The four-letter vacuum expression for padded words; invalid terms are
    zero automatically, as required for the rectangular moment estimate. -/
theorem padded_tr4_control (S : W → A)
    (h4 : ∀ i j l k, Valid b i → Valid b j → Valid b l → Valid b k →
      τ (S i*S j*S l*S k) = traceReal (tensorTrace1 (allSiteQuads b (i,j,l,k)))) :
    ∀ i j l k, |τ (pad b S i * pad b S j * pad b S l * pad b S k)| ≤ tensorKernel r (i,j,l,k) := by
  intro i j l k
  by_cases hi : Valid b i <;> by_cases hj : Valid b j <;>
    by_cases hl : Valid b l <;> by_cases hk : Valid b k
  all_goals try (simp [pad,hi,hj,hl,hk,tensorKernel_nonneg])
  rw [h4 i j l k hi hj hl hk]
  exact tr4_control b (i,j,l,k) hi hj hl hk

theorem padded_trace_diff_control (S : W → A)
    (h4 : ∀ i j l k, Valid b i → Valid b j → Valid b l → Valid b k →
      τ (S i*S j*S l*S k) = traceReal (tensorTrace1 (allSiteQuads b (i,j,l,k)))) :
    ∀ i j l k, |τ (pad b S i * pad b S j * pad b S l * pad b S k) -
      τ (pad b S i * pad b S l * pad b S j * pad b S k)| ≤
      tensorKernel r (i,j,l,k) * ∑ v : ν, onAll (support b) v (i,j,l,k) := by
  intro i j l k
  have hn : 0 ≤ tensorKernel r (i,j,l,k) * ∑ v : ν, onAll (support b) v (i,j,l,k) :=
    mul_nonneg (tensorKernel_nonneg _ _) (Finset.sum_nonneg fun v hv => by
      unfold onAll; split <;> norm_num)
  by_cases hi : Valid b i <;> by_cases hj : Valid b j <;>
    by_cases hl : Valid b l <;> by_cases hk : Valid b k
  all_goals try (simp [pad,hi,hj,hl,hk,hn])
  rw [h4 i j l k hi hj hl hk, h4 i l j k hi hl hj hk]
  have hswap : tensorTrace1 (allSiteQuads b (i,l,j,k)) =
      tensorTrace2 (allSiteQuads b (i,j,l,k)) := by
    unfold tensorTrace1 tensorTrace2 allSiteQuads
    simp only [List.all_map]
    rfl
  rw [hswap]
  exact trace_difference_control b (i,j,l,k) hi hj hl hk


@[simp] theorem pad_idem {E : Type*} [Zero E] (f : W → E) (i : W) :
    pad b (pad b f) i = pad b f i := by
  by_cases hi : Valid b i <;> simp [pad,hi]

@[simp] theorem pad_masked (f : W → ℝ) (v : ν) (i : W) :
    pad b (masked (pad b f) (support b) v) i =
      masked (pad b f) (support b) v i := by
  by_cases hi : Valid b i <;> by_cases hv : support b v i <;> simp [pad,masked,hi,hv]

/-- Lemma 6.2, first inequality. This removes all analytic and combinatorial
    moment assumptions: only vacuum factorization and self-adjointness remain. -/
theorem padded_fourth_estimate (S : W → A) (f : W → ℝ)
    (hs : ∀ i, Valid b i → star (S i) = S i)
    (h2 : ∀ i j, Valid b i → Valid b j →
      τ (S i * S j) = traceReal (tensorTraceTwo b i j))
    (h4 : ∀ i j l k, Valid b i → Valid b j → Valid b l → Valid b k →
      τ (S i*S j*S l*S k) = traceReal (tensorTrace1 (allSiteQuads b (i,j,l,k)))) :
    τ (series (pad b S) (pad b f) * series (pad b S) (pad b f) *
      series (pad b S) (pad b f) * series (pad b S) (pad b f)) ≤
      (3 : ℝ)^r * (τ (star (series (pad b S) (pad b f)) * series (pad b S) (pad b f)))^2 := by
  rw [padded_trace_orthonormal τ b S _ hs h2]
  simp only [pad_idem]
  calc
    _ ≤ moment (fun i j l k => tensorKernel r (i,j,l,k))
      (fun i => |pad b f i|) (fun i => |pad b f i|) (fun i => |pad b f i|) (fun i => |pad b f i|) :=
        fourth_trace_majorant τ (pad b S) (pad b f) _ (padded_tr4_control τ b S h4)
    _ ≤ _ := by
      rw [QuditIntegrated62.moment_eq_quad]
      simpa only [sq_abs] using fourth_moment r (fun i => |pad b f i|) (fun i => abs_nonneg _)

/-- Lemma 6.2, commutator inequality, for every finite block partition.
    The same concrete vacuum factorization plus traciality suffices. -/
theorem padded_commutator_estimate (S : W → A) (f g : W → ℝ)
    (hs : ∀ i, Valid b i → star (S i) = S i)
    (h2 : ∀ i j, Valid b i → Valid b j →
      τ (S i * S j) = traceReal (tensorTraceTwo b i j))
    (h4 : ∀ i j l k, Valid b i → Valid b j → Valid b l → Valid b k →
      τ (S i*S j*S l*S k) = traceReal (tensorTrace1 (allSiteQuads b (i,j,l,k))))
    (hcyc : ∀ x y : A, τ (x*y) = τ (y*x)) :
    τ (star (commutator (series (pad b S) (pad b f)) (series (pad b S) (pad b g))) *
      commutator (series (pad b S) (pad b f)) (series (pad b S) (pad b g))) ≤
      2 * (3 : ℝ)^r * ∑ v : ν,
        τ (star (series (pad b S) (masked (pad b f) (support b) v)) *
          series (pad b S) (masked (pad b f) (support b) v)) *
        τ (star (series (pad b S) (masked (pad b g) (support b) v)) *
          series (pad b S) (masked (pad b g) (support b) v)) := by
  simp_rw [padded_trace_orthonormal τ b S _ hs h2, pad_masked]
  let F := pad b f
  let G := pad b g
  calc
    _ ≤ 2 * moment (fun i j l k => tensorKernel r (i,j,l,k) *
      (∑ v : ν, onAll (support b) v (i,j,l,k))) (fun i => |F i|) (fun i => |F i|)
      (fun i => |G i|) (fun i => |G i|) :=
        commutator_trace_majorant τ hcyc (pad b S) F G (pad_selfadjoint b S hs) _
          (padded_trace_diff_control τ b S h4)
    _ = 2 * ∑ v : ν, ∑ q : QuditFourth.Quad W,
      quadWeight (masked (fun i => |F i|) (support b) v)
        (masked (fun i => |G i|) (support b) v) q * tensorKernel r q := by
      congr 1
      rw [QuditIntegrated62.moment_eq_quad r (fun q : QuditFourth.Quad W => tensorKernel r q * (∑ v : ν, onAll (support b) v q)) _ _ _ _]
      rw [← common_site_sum_exchange (tensorKernel r) (support b)]
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight wt
      ring
    _ ≤ 2 * ∑ v : ν, (3 : ℝ)^r *
      (∑ i, masked F (support b) v i ^ 2) * (∑ i, masked G (support b) v i ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro v hv
      have hf : ∀ i, 0 ≤ masked (fun i => |F i|) (support b) v i := by
        intro i
        unfold masked
        split <;> positivity
      have hg : ∀ i, 0 ≤ masked (fun i => |G i|) (support b) v i := by
        intro i
        unfold masked
        split <;> positivity
      have hm := mixed_pair_moment r _ _ hf hg
      simp_rw [QuditIntegrated62.masked_abs_sq] at hm
      convert hm using 1
      apply Finset.sum_congr rfl
      intro q hq
      unfold quadWeight wt
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      ring

#print axioms padded_trace_orthonormal
#print axioms padded_tr4_control
#print axioms padded_trace_diff_control
#print axioms padded_fourth_estimate
#print axioms padded_commutator_estimate
end PaddedOperators
end
end QuditBlockTrace
