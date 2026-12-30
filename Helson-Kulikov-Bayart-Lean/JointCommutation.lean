import CrossEnergy
noncomputable section
namespace Helson
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
variable {n : ℕ} {p : ℝ}
abbrev OneDisk (p : ℝ) := Lp ℂ 2 (bergman p)

theorem disk_real_inner (x y : DiskHilbert n p) :
    ⟪x,y⟫ = RCLike.re (@inner ℂ _ _ x y) := by
  linarith [norm_add_sq_real x y,norm_add_sq (𝕜 := ℂ) x y]

theorem slice_inner (hp : 1 < p) (i : Fin (n+1)) (a b : OneDisk p)
    (u v : DiskHilbert n p) :
    @inner ℂ _ _ (coordSlice hp i a u) (coordSlice hp i b v) =
      @inner ℂ _ _ a b * @inner ℂ _ _ u v := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  rw [L2.inner_def,L2.inner_def a b,L2.inner_def u v,← integral_prod_mul]
  rw [← (extract_preserving hp i).integral_comp']
  apply integral_congr_ae
  filter_upwards [coord_ae hp i a u,coord_ae hp i b v] with x h k
  rw [h,k]
  change @inner ℂ _ _ (a (x i) * u (x ∘ i.succAbove)) (b (x i) * v (x ∘ i.succAbove)) =
    @inner ℂ _ _ (a (x i)) (b (x i)) * @inner ℂ _ _ (u (x ∘ i.succAbove)) (v (x ∘ i.succAbove))
  simp only [RCLike.inner_apply,map_mul]
  ring

theorem slice_adjoint (hp : 1 < p) (i : Fin (n+1)) (a b : OneDisk p)
    (v : DiskHilbert n p) :
    (coordSlice hp i a).adjoint (coordSlice hp i b v) = (@inner ℂ _ _ a b) • v := by
  apply ext_inner_left ℝ
  intro u
  rw [adjoint_inner_right,disk_real_inner,disk_real_inner u,
    slice_inner,inner_smul_right]

theorem slice_scalar (hp : 1 < p) (i : Fin (n+1)) (a : OneDisk p)
    (v : DiskHilbert n p) (z : ℂ) :
    coordSlice hp i a (z • v) = coordSlice hp i (z • a) v := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h1 : ∀ᵐ y ∂(bergman p).prod (bergmanLaw n p), (z • a : OneDisk p) y.1 = z * a y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul z a)
  have h2 : ∀ᵐ y ∂(bergman p).prod (bergmanLaw n p), (z • v : DiskHilbert n p) y.2 = z * v y.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul z v)
  apply Lp.ext
  filter_upwards [coord_ae hp i a (z • v),coord_ae hp i (z • a) v,
    (extract_preserving hp i).quasiMeasurePreserving.ae h1,
    (extract_preserving hp i).quasiMeasurePreserving.ae h2] with x h k l r
  change (z • a : OneDisk p) (x i) = z * a (x i) at l
  change (z • v : DiskHilbert n p) (x ∘ i.succAbove) = z * v (x ∘ i.succAbove) at r
  rw [h,k,l,r]
  ring

def leftSlice (hp : 1 < p) (i : Fin (n+1)) (v : DiskHilbert n p) :
    OneDisk p →ₗ[ℝ] DiskHilbert (n+1) p where
  toFun a := coordSlice hp i a v
  map_add' a b := by
    letI := bergman_probability hp
    letI := bergman_law_probability n hp
    have h : ∀ᵐ y ∂(bergman p).prod (bergmanLaw n p), (a+b : OneDisk p) y.1 = a y.1 + b y.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add a b)
    apply Lp.ext
    filter_upwards [coord_ae hp i (a+b) v,coord_ae hp i a v,coord_ae hp i b v,
      Lp.coeFn_add (coordSlice hp i a v) (coordSlice hp i b v),
      (extract_preserving hp i).quasiMeasurePreserving.ae h] with x ha hb hc hd he
    change (a+b : OneDisk p) (x i) = a (x i) + b (x i) at he
    rw [ha,hd,Pi.add_apply,hb,hc,he,add_mul]
  map_smul' r a := by
    change coordSlice hp i (r • a) v = r • coordSlice hp i a v
    rw [← Complex.coe_smul,← slice_scalar,Complex.coe_smul,map_smul]

def CutData.factor (q : CutData p) (a : OneDisk p) : OneDisk p :=
  let e := cutMap q.ht q.B
  cutMap q.hs a + q.d • ((‖e‖^2 + q.ρ)⁻¹ • ((@inner ℂ _ _ e (cutMap q.ht a)) • e))

set_option maxHeartbeats 800000 in
theorem factor_action (hp : 1 < p) (i : Fin (n+1)) (q : CutData p)
    (a : OneDisk p) (v : DiskHilbert n p) :
    q.op hp i (coordSlice hp i a v) = coordSlice hp i (q.factor a) v := by
  let e := cutMap q.ht q.B
  let A := coordSlice hp i e
  let G := coordSlice hp i a v
  let r := (‖e‖^2+q.ρ)⁻¹
  change coordCut i q.hs G + q.d • A (r • A.adjoint (coordCut i q.ht G)) =
    leftSlice hp i v (cutMap q.hs a + q.d • (r • (@inner ℂ _ _ e (cutMap q.ht a) • e)))
  unfold A G
  rw [coord_restrict,coord_restrict,slice_adjoint,map_smul,slice_scalar,
    map_add,map_smul,map_smul]
  rfl

#print axioms factor_action
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {p : ℝ}

def IsPure (c : ℂ) (f : Fin n → OneDisk p) (G : DiskHilbert n p) : Prop :=
  ⇑G =ᵐ[bergmanLaw n p] fun y => (∏ j, f j (y j)) * c

theorem pure_unique {c : ℂ} {f : Fin n → OneDisk p} {G H : DiskHilbert n p}
    (hg : IsPure c f G) (hh : IsPure c f H) : G = H := Lp.ext (Filter.EventuallyEq.trans hg (Filter.EventuallyEq.symm hh))

theorem pure_insert (hp : 1 < p) {c : ℂ} (f : Fin (n+1) → OneDisk p)
    (i : Fin (n+1)) {v : DiskHilbert n p} (hv : IsPure c (f ∘ i.succAbove) v) :
    IsPure c f (coordSlice hp i (f i) v) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h : ∀ᵐ z ∂(bergman p).prod (bergmanLaw n p),
      v z.2 = (∏ j, f (i.succAbove j) (z.2 j)) * c :=
    Measure.quasiMeasurePreserving_snd.ae hv
  unfold IsPure
  filter_upwards [coord_ae hp i (f i) v,(extract_preserving hp i).quasiMeasurePreserving.ae h]
    with y a b
  change v (y ∘ i.succAbove) = (∏ j, f (i.succAbove j) (y (i.succAbove j))) * c at b
  rw [a,b,Fin.prod_univ_succAbove (fun j => f j (y j)) i,mul_assoc]

theorem pure_exists (hp : 1 < p) (c : ℂ) (f : Fin n → OneDisk p) :
    ∃ G, IsPure c f G := by
  induction n with
  | zero =>
    letI := bergman_law_probability 0 hp
    have h : MemLp (fun _ : Fin 0 → ℂ => c) 2 (bergmanLaw 0 p) := memLp_const c
    refine ⟨h.toLp _,?_⟩
    unfold IsPure
    simpa only [Finset.univ_eq_empty,Finset.prod_empty,one_mul] using h.coeFn_toLp
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (f ∘ (0 : Fin (n+1)).succAbove)
    exact ⟨_,pure_insert hp f 0 hv⟩

def changeFactor (q : CutData p) (i : Fin n) (f : Fin n → OneDisk p) :=
  Function.update f i (q.factor (f i))

theorem pure_step (hp : 1 < p) {c : ℂ} {f : Fin (n+1) → OneDisk p}
    {G : DiskHilbert (n+1) p} (hg : IsPure c f G) (q : CutData p) (i : Fin (n+1)) :
    IsPure c (changeFactor q i f) (q.op hp i G) := by
  obtain ⟨v,hv⟩ := pure_exists hp c (f ∘ i.succAbove)
  rw [pure_unique hg (pure_insert hp f i hv),factor_action]
  have he : (changeFactor q i f) ∘ i.succAbove = f ∘ i.succAbove := by
    funext j
    simp [changeFactor,Fin.succAbove_ne]
  have k := pure_insert hp (c := c) (changeFactor q i f) i (v := v) (he.symm ▸ hv)
  simpa only [changeFactor,Function.update_self] using k

theorem pure_comm (hp : 1 < p) {c : ℂ} {f : Fin (n+1) → OneDisk p}
    {G : DiskHilbert (n+1) p} (hg : IsPure c f G) (q r : CutData p)
    {i j : Fin (n+1)} (h : i ≠ j) :
    q.op hp i (r.op hp j G) = r.op hp j (q.op hp i G) := by
  have e : changeFactor q i (changeFactor r j f) = changeFactor r j (changeFactor q i f) := by
    unfold changeFactor
    rw [Function.update_of_ne h,Function.update_of_ne h.symm,Function.update_comm h.symm]
  have k := pure_step hp (pure_step hp hg r j) q i
  rw [e] at k
  exact pure_unique k (pure_step hp (pure_step hp hg q i) r j)

#print axioms pure_comm
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {p : ℝ} {n : ℕ}

theorem pure_total (hp : 1 < p) (G : DiskHilbert n p)
    (h : ∀ c f F, IsPure c f F → ⟪F,G⟫ = 0) : G = 0 := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  have ig : Integrable (⇑G) μ := (Lp.memLp G).integrable (by norm_num)
  have box (S : Fin n → Set ℂ) (hs : ∀ j, MeasurableSet (S j)) :
      ∫ x in Set.univ.pi S, G x ∂μ = 0 := by
    let U := Set.univ.pi S
    have hu : MeasurableSet U := MeasurableSet.univ_pi hs
    let f : Fin n → OneDisk p := fun i =>
      indicatorConstLp 2 (hs i) (measure_ne_top (bergman p) _) (1:ℂ)
    have hi (i : Fin n) : ∀ᵐ x ∂μ, f i (x i) = (S i).indicator (fun _ => (1:ℂ)) (x i) := by
      have he : ⇑(f i) =ᵐ[bergman p] (S i).indicator (fun _ => (1:ℂ)) :=
        indicatorConstLp_coeFn
      exact ae_iff.mpr (Measure.pi_eval_preimage_null (fun _ : Fin n => bergman p)
        (i := i) (ae_iff.mp he))
    let c := ∫ x in U, G x ∂μ
    let F := indicatorConstLp 2 hu (measure_ne_top μ _) c
    have hf : IsPure c f F := by
      have ha : ⇑F =ᵐ[μ] U.indicator (fun _ => c) := indicatorConstLp_coeFn
      unfold IsPure
      filter_upwards [ha,ae_all_iff.mpr hi] with x a b
      rw [a]
      by_cases hx : x ∈ U
      · have k (i : Fin n) : f i (x i) = 1 :=
          (b i).trans (Set.indicator_of_mem (hx i (Set.mem_univ i)) _)
        rw [Set.indicator_of_mem hx]
        simp [k]
      · have hn : ¬ ∀ i, x i ∈ S i := fun e => hx (fun i _ => e i)
        obtain ⟨i,hi'⟩ := not_forall.mp hn
        have k : f i (x i) = 0 := (b i).trans (Set.indicator_of_not_mem hi' _)
        rw [Set.indicator_of_not_mem hx,Finset.prod_eq_zero (Finset.mem_univ i) k,zero_mul]
    have he := h c f F hf
    have hh : ⟪F,G⟫ = ⟪c,c⟫ :=
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ hu (measure_ne_top μ _) c G
    rw [hh] at he
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp he
  have hu : (∫ x, G x ∂μ) = 0 := by
    simpa using box (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
  have hall (s : Set (Fin n → ℂ)) (hs : MeasurableSet s) : (∫ x in s, G x ∂μ) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => (∫ x in t, G x ∂μ) = 0)
      (generateFrom_pi (α := fun _ : Fin n => ℂ)).symm
      (isPiSystem_pi (α := fun _ : Fin n => ℂ)) ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨S,hS,rfl⟩
      exact box S (fun i => hS i (Set.mem_univ i))
    · intro t ht ih
      rw [setIntegral_compl ht ig,hu,ih,sub_zero]
    · intro t hd hm ih
      rw [integral_iUnion hm hd ig.integrableOn]
      simp [ih]
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (bergmanLaw n p)).symm
  exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero G (by norm_num) (by norm_num)
    (fun _ _ _ => ig.integrableOn) (fun s hs _ => hall s hs)

#print axioms pure_total
theorem regular_commute (hp : 1 < p) (q r : CutData p)
    {i j : Fin (n+1)} (h : i ≠ j) : Commute (q.op hp i) (r.op hp j) := by
  let P := q.op hp i
  let Q := r.op hp j
  have sp : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫ := (q.ordered hp i).small.sym
  have sq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫ := (r.ordered hp j).small.sym
  show P * Q = Q * P
  apply ContinuousLinearMap.ext
  intro G
  change P (Q G) = Q (P G)
  apply sub_eq_zero.mp
  apply pure_total hp
  intro c f F hf
  have e : P (Q F) = Q (P F) := pure_comm hp hf q r h
  rw [inner_sub_right,← sp F (Q G),← sq F (P G),← sq (P F) G,← sp (Q F) G,e,sub_self]

#print axioms regular_commute

theorem family_tail_bound {d : ℝ} (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    (q : Fin (n+1) → CutData p) (G : DiskHilbert (n+1) p)
    (hu : ∀ i, ∃ u : DiskHilbert n p, ‖u‖ ≤ 1 ∧
      (q i).ρ = ‖coordCut i (q i).ht (G - coordSlice hp i (q i).B u)‖^2) :
    spinEnergy p s G ≤ (1+d)*((∫ y in {y : Fin (n+1) → ℂ | ∀ i, y i ∈ (q i).keep}ᶜ,
        ‖G y‖^2 ∂bergmanLaw (n+1) p) +
      ((List.finRange (n+1)).map fun i => 2*(q i).d*(q i).ρ).sum) +
      (1+d⁻¹)*∑ j, coordEnergy p s j ((q j).op hp j G) := by
  exact family_tail_of_commute hp hs hd q G (fun i j h => regular_commute hp (q i) (q j) h) hu

#print axioms family_tail_bound
end Helson
