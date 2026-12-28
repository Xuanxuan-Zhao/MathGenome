import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SFirstChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace JointTopology.FirstChart
open HandleData SurgeryData RimData Set Filter Topology
open CancelData (Point Y P H firstRegion Width)
open scoped ContDiff
universe u
set_option maxHeartbeats 600000


theorem axesChart : axesType := by
  intro q R
  let E : V (q+1) ≃ₗ[ℝ] ℝ × V q :=
    { toFun := fun x => (x 0, WithLp.toLp 2 (fun i => x i.succ))
      invFun := fun y => WithLp.toLp 2 (Fin.cons y.1 (fun i => y.2 i))
      left_inv := by
        intro x
        ext i
        cases i using Fin.cases <;> simp
      right_inv := by
        intro y
        apply Prod.ext
        · simp
        · ext i
          simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨⟨R.toContinuousLinearEquiv.trans E.toContinuousLinearEquiv, ?_⟩, fun v => ⟨rfl,fun i => rfl⟩⟩
  intro v
  change ‖v‖^2 = (R v 0)^2 + ‖(E (R v)).2‖^2
  rw [← R.norm_map v, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
    EuclideanSpace.real_norm_sq_eq]
  rfl

variable {k q : ℕ} [NeZero k] [NeZero q]

omit [NeZero q] in
lemma firstBound (A : Axes q) (v : V (q+1)) : -‖v‖ ≤ (A.split v).1 := by
  nlinarith [A.norm v, sq_nonneg ‖(A.split v).2‖, norm_nonneg v]

omit [NeZero k] in
lemma scaleSq (x : V k) {y : ℝ} (hy : 0 < y) :
    ‖Real.sqrt y • x‖^2 = y * ‖x‖^2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hy.le]

lemma smoothY : ContDiff ℝ ∞ (@Y k q _ _) :=
  (contDiff_fst.norm_sq ℝ).add contDiff_snd.fst

lemma smoothP : ContDiff ℝ ∞ (@P k q _ _) :=
  (contDiff_const.sub ((smoothY.sub contDiff_const).pow 2)).sub (contDiff_snd.snd.norm_sq ℝ)

lemma transSq (A : Axes q) (p : Point k q) : ‖transverse A p‖^2 = 1 - P p := by
  rw [A.norm]
  simp only [transverse, ContinuousLinearEquiv.apply_symm_apply, P]
  ring

lemma smoothTrans (A : Axes q) : ContDiff ℝ ∞ (@transverse k q _ _ A) :=
  A.split.symm.contDiff.comp ((smoothY.sub contDiff_const).prodMk contDiff_snd.snd)

lemma blockFacts (A : Axes q) (w : V k × V (q+1)) (hw : ‖w.2‖ ≤ 1) :
    ContDiffAt ℝ ∞ (block A) w ∧ Y (block A w) = 3 + (A.split w.2).1 ∧
    P (block A w) = 1 - ‖w.2‖^2 ∧ back A (block A w) = w ∧
    ((block A w).2.1 = 0 ↔ ‖w.1‖ = 1) ∧ (0 ≤ (block A w).2.1 ↔ ‖w.1‖ ≤ 1) := by
  have h : 0 < 3 + (A.split w.2).1 := by linarith [firstBound A w.2]
  have hy : Y (block A w) = 3 + (A.split w.2).1 := by
    simp only [Y,block,scaleSq w.1 h]
    ring
  refine ⟨?_,hy,?_,?_,?_,?_⟩
  · have hf : ContDiffAt ℝ ∞ (fun z : V k × V (q+1) => 3 + (A.split z.2).1) w :=
      contDiffAt_const.add (A.split.contDiff.comp contDiff_snd).fst.contDiffAt
    exact ((hf.sqrt h.ne').smul contDiffAt_fst).prodMk
      ((hf.mul (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ))).prodMk
        (A.split.contDiff.comp contDiff_snd).snd.contDiffAt)
  · rw [P,hy,add_sub_cancel_left,A.norm]
    simp only [block]
    ring
  · unfold back transverse
    rw [hy,add_sub_cancel_left]
    simp only [block, inv_smul_smul₀ (Real.sqrt_pos.2 h).ne', Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]
  · simp only [block,mul_eq_zero, h.ne', false_or]
    constructor <;> intro he <;> nlinarith [norm_nonneg w.1]
  · simp only [block,mul_nonneg_iff_of_pos_left h]
    constructor <;> intro he <;> nlinarith [norm_nonneg w.1]

lemma ypos (p : Point k q) (hp : 0 ≤ P p) : 0 < Y p := by
  unfold P at hp
  nlinarith [sq_nonneg ‖p.2.2‖]

lemma inverseBlock (A : Axes q) (p : Point k q) (h : 0 < Y p) :
    block A (back A p) = p := by
  simp only [block,back,transverse,ContinuousLinearEquiv.apply_symm_apply,
    (show 3 + (Y p - 3) = Y p by ring), smul_inv_smul₀ (Real.sqrt_pos.2 h).ne']
  apply Prod.ext
  · rfl
  apply Prod.ext
  · dsimp
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt h.le,
      mul_sub,mul_one,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul,Y]
    ring
  · rfl

theorem handleChart : handleType := by
  intro k q _ _ A
  have hb (p : Point k q) (hp : 0 ≤ P p) : ‖(back A p).2‖ ≤ 1 := by
    change ‖transverse A p‖ ≤ 1
    nlinarith [transSq A p]
  refine ⟨blockFacts A,?_,?_⟩
  · intro p hp
    have h := ypos p hp
    have he := inverseBlock A p h
    refine ⟨h,?_,he,hb p hp,?_⟩
    · exact (((smoothY.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne').smul
        contDiffAt_fst).prodMk (smoothTrans A).contDiffAt
    · have ht := (blockFacts A _ (hb p hp)).2.2.2.2.2
      rw [he] at ht
      exact ht.symm
  · ext p
    constructor
    · rintro ⟨w,rfl⟩
      have hf := blockFacts A (w.1.val,w.2.val) w.2.property
      refine ⟨hf.2.2.2.2.2.mpr w.1.property,?_⟩
      rw [hf.2.2.1]
      dsimp
      nlinarith [w.2.property,norm_nonneg w.2.val]
    · rintro ⟨hh,hp⟩
      have he := inverseBlock A p (ypos p hp)
      have ht := (blockFacts A _ (hb p hp)).2.2.2.2.2
      rw [he] at ht
      exact ⟨(⟨_,ht.mp hh⟩,⟨_,hb p hp⟩),he⟩

lemma inverseSide (A : Axes q) (p : Point k q) (hp : p.1 ≠ 0) :
    ‖(recover A p).1‖ = 1 ∧ side A (recover A p) = p := by
  have hn := norm_ne_zero_iff.mpr hp
  constructor
  · simp [recover,norm_smul,hn]
  · simp only [side,recover,transverse,ContinuousLinearEquiv.apply_symm_apply,
      (show 3 + (Y p - 3) - p.2.1 = ‖p.1‖^2 by unfold Y; ring),
      Real.sqrt_sq (norm_nonneg _),smul_inv_smul₀ hn,Prod.mk.eta]

lemma sideFacts (A : Axes q) (x : V k) (hx : ‖x‖ = 1) (v : V (q+1)) (t : ℝ)
    (h : 0 < 3 + (A.split v).1 - t) :
    let z := (x,v,t)
    let p := side A z
    ContDiffAt ℝ ∞ (side A) z ∧ ContDiffAt ℝ ∞ (recover A) p ∧
      recover A p = z ∧ Y p = 3 + (A.split v).1 ∧
      P p = 1 - ‖v‖^2 ∧ p.2.1 = t ∧
      (t = 0 → p = block A (x,v)) := by
  intro z p
  have hy : Y p = 3 + (A.split v).1 := by
    simp [Y,p,z,side,scaleSq x h,hx]
  have hn : ‖p.1‖ = Real.sqrt (3 + (A.split v).1 - t) := by
    simp [p,z,side,norm_smul,hx]
  have hn' : ‖p.1‖ ≠ 0 := hn ▸ (Real.sqrt_pos.mpr h).ne'
  refine ⟨?_,?_,?_,hy,?_,rfl,?_⟩
  · have hf : ContDiffAt ℝ ∞ (fun w : V k × V (q+1) × ℝ =>
        3 + (A.split w.2.1).1 - w.2.2) z :=
      (contDiffAt_const.add (A.split.contDiff.comp contDiff_snd.fst).fst.contDiffAt).sub
        contDiffAt_snd.snd
    exact ((hf.sqrt h.ne').smul contDiffAt_fst).prodMk (contDiffAt_snd.snd.prodMk
      (A.split.contDiff.comp contDiff_snd.fst).snd.contDiffAt)
  · exact (((contDiffAt_fst.norm ℝ (norm_ne_zero_iff.mp hn')).inv hn').smul
      contDiffAt_fst).prodMk ((smoothTrans A).contDiffAt.prodMk contDiffAt_snd.fst)
  · unfold recover transverse
    rw [hy,add_sub_cancel_left,hn]
    simp only [p,z,side,inv_smul_smul₀ (Real.sqrt_pos.mpr h).ne',
      Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  · rw [P,hy,add_sub_cancel_left,A.norm]
    simp only [p,z,side]
    ring
  · intro ht
    simp [p,z,side,block,ht,hx]

theorem collarChart : collarType.{u} := by
  intro d k q _ _ L a A
  obtain ⟨s,hs,b,hb,he⟩ := Surgery.extend (Nat.succ_pos q) a
  let r := min s (2:ℝ)
  have hr : 1 < r := lt_min hs (by norm_num)
  let j : {v : V (q+1) // ‖v‖ ≤ r} → {v : V (q+1) // ‖v‖ ≤ s} :=
    fun v => ⟨v.val,v.property.trans (min_le_left _ _)⟩
  have hj : IsEmbedding j :=
    .of_comp (by unfold j; fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  refine ⟨r,hr,b ∘ Prod.map id j,⟨hb.1.comp (.prodMap .id hj),?_⟩,
    fun p => he p,?_,inverseSide A⟩
  · intro p n S f x h
    exact hb.2 _ n S (Prod.map id j ∘ f) x (congrArg (Prod.map id j) h)
  · intro w t ht
    apply sideFacts A _ w.1.property
    have hw : ‖w.2.val‖ ≤ 2 := w.2.property.trans (min_le_right _ _)
    linarith [firstBound A w.2.val,(abs_lt.mp ht).2]

theorem roundChart : roundType := by
  intro k q _ _ r e
  let φ := (r e.val e.property).choose
  obtain ⟨hs,_,hb,hm,hmax⟩ := (r e.val e.property).choose_spec
  refine ⟨hm.comp (contDiff_snd.fst.neg.prodMk smoothP),fun x => -φ x,
    hs.neg,fun x hx => congrArg Neg.neg ((hb x).2.2.2 hx),?_⟩
  intro p a b
  have ht := hmax a b
  change (0 ≤ DRound.smoothMax φ a b ↔ -φ (a-b) ≤ a+b) ∧
    ((p.2.1 ≤ 0 ∨ (0 ≤ p.2.1 ∧ 0 ≤ b)) → 0 ≤ DRound.smoothMax φ a b) ∧
    ((a,b) ∉ square (2*e.val) → (0 ≤ DRound.smoothMax φ a b ↔ _))
  have hi : (p.2.1 ≤ 0 ∨ (0 ≤ p.2.1 ∧ 0 ≤ b)) → 0 ≤ DRound.smoothMax φ a b := by
    intro h
    apply le_trans _ ht.1
    rcases h with h|h
    · exact le_max_of_le_left (neg_nonneg.mpr h)
    · exact le_max_of_le_right h.2
  refine ⟨by unfold DRound.smoothMax; constructor <;> intro h <;> linarith, hi,
    fun hout => ⟨?_,hi⟩⟩
  intro h
  by_cases ha : p.2.1 ≤ 0
  · exact Or.inl ha
  refine Or.inr ⟨(not_le.mp ha).le,?_⟩
  by_contra! hneg
  have han : a < 0 := neg_neg_of_pos (not_le.mp ha)
  have hmneg := max_lt han hneg
  have hd : |a-b| < e.val := by
    by_contra! he
    exact hmneg.not_ge ((ht.2.2.1 he) ▸ h : 0 ≤ max a b)
  apply hout
  have hpos := e.property
  have hm' : 0 ≤ max a b + e.val / 2 := h.trans ht.2.1
  rcases max_choice a b with he|he <;> rw [he] at hm' <;>
    constructor <;> apply abs_lt.mpr <;> dsimp only <;> constructor <;>
    linarith [(abs_lt.mp hd).1,(abs_lt.mp hd).2]

theorem rimChart : rimType := by
  intro k q _ _ p hp
  obtain ⟨A,_⟩ := axesChart q (LinearIsometryEquiv.refl ℝ _)
  have hh : p.2.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst hp)
  have hb : P p = 0 := congrArg Prod.snd hp
  have hy := ypos p hb.ge
  have hx : p.1 ≠ 0 := by
    intro he
    simp [Y,he,hh] at hy
  let x := (recover A p).1
  let v := transverse A p
  have hunit : ‖v‖^2 = 1 := by rw [transSq,hb,sub_zero]
  have hθ : ‖x‖ = 1 := (inverseSide A p hx).1
  let f : Plane → V k × V (q+1) × ℝ :=
    fun y => (x,Real.sqrt (1-y.2) • v,-y.1)
  have hf0 : f 0 = recover A p := by
    simp [f,x,v,recover,hh]
  have hf : ContDiffAt ℝ ∞ f 0 :=
    contDiffAt_const.prodMk ((((contDiffAt_const.sub contDiffAt_snd).sqrt
      (by simp : (1:ℝ) - (0 : Plane).2 ≠ 0)).smul contDiffAt_const).prodMk
      contDiffAt_fst.neg)
  let g : Plane → ℝ := fun y => 3 + (A.split (f y).2.1).1 - (f y).2.2
  have hg : 0 < g 0 := by
    unfold g
    rw [hf0]
    simp only [recover,transverse,ContinuousLinearEquiv.apply_symm_apply,hh]
    linarith
  have hc : ContinuousAt g 0 :=
    (continuousAt_const.add (A.split.continuous.continuousAt.comp hf.continuousAt.snd.fst).fst).sub
      hf.continuousAt.snd.snd
  let s := side A ∘ f
  have hs0 : s 0 = p := by
    unfold s
    rw [Function.comp_apply,hf0,(inverseSide A p hx).2]
  have hs : ContDiffAt ℝ ∞ s 0 :=
    (sideFacts A x hθ (f 0).2.1 (f 0).2.2 hg).1.comp 0 hf
  have he : normals ∘ s =ᶠ[𝓝 0] id := by
    filter_upwards [hc.eventually (lt_mem_nhds hg),
      (continuous_snd.continuousAt (x := (0 : Plane))).eventually
        (gt_mem_nhds (show (0 : Plane).2 < 1 by simp))] with y h1 h2
    have ht : P (s y) = 1 - ‖(f y).2.1‖^2 :=
      (sideFacts A x hθ (f y).2.1 (f y).2.2 h1).2.2.2.2.1
    change (- -y.1,P (s y)) = y
    rw [ht,neg_neg]
    simp only [f,scaleSq v (sub_pos.mpr h2),hunit,mul_one,sub_sub_cancel]
  have hn : ContDiffAt ℝ ∞ normals p :=
    contDiffAt_snd.fst.neg.prodMk smoothP.contDiffAt
  refine ⟨hn,s,hs0,hs,he,?_⟩
  have hd : DifferentiableAt ℝ normals (s 0) := hs0.symm ▸ hn.differentiableAt (by simp)
  have heq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp 0 hd (hs.differentiableAt (by simp)),hs0,fderiv_id] at heq
  intro y
  exact ⟨fderiv ℝ s 0 y, DFunLike.congr_fun heq y⟩

end JointTopology.FirstChart
