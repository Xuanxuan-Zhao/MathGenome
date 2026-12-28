import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRadialBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.Radial
open CancelData Set Filter Topology
open scoped ContDiff

private theorem maxPos (r : DRound.Rounding) (e : Width)
    {a b : ℝ → ℝ} {u v : ℝ} (ha : HasDerivAt a u 1) (hb : HasDerivAt b v 1)
    (hu : b 1 - a 1 ≤ e.val → 0 < u) (hv : a 1 - b 1 ≤ e.val → 0 < v) :
    0 < deriv (fun t => M r e (a t) (b t)) 1 := by
  have h := (r e.val e.property).choose_spec
  by_cases h₁ : b 1 - a 1 ≤ e.val
  · by_cases h₂ : a 1 - b 1 ≤ e.val
    · let φ := (r e.val e.property).choose
      have d : HasDerivAt φ (deriv φ (a 1 - b 1)) (a 1 - b 1) :=
        (h.1.differentiable (by simp) _).hasDerivAt
      have hd : HasDerivAt (fun t => M r e (a t) (b t))
          ((u + v + deriv φ (a 1 - b 1) * (u-v))/2) 1 :=
        ((ha.add hb).add (d.comp 1 (ha.sub hb))).div_const 2
      rw [hd.deriv]
      have bd : |deriv φ (a 1 - b 1)| ≤ 1 := (h.2.2.1 _).2.2.1
      obtain ⟨l,g⟩ := abs_le.mp bd
      rcases le_total u v with w|w
      · nlinarith [hu h₁, mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr w)]
      · nlinarith [hv h₂, mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr w)]
    · have eq : (fun t => M r e (a t) (b t)) =ᶠ[𝓝 1] a := by
        filter_upwards [(ha.continuousAt.sub hb.continuousAt).eventually
          (lt_mem_nhds (lt_of_not_ge h₂))] with t ht
        change e.val < a t - b t at ht
        exact ((h.2.2.2.2 _ _).2.2.1 (ht.le.trans (le_abs_self _))).trans
          (max_eq_left (by linarith [e.property]))
      rw [eq.deriv_eq, ha.deriv]
      exact hu h₁
  · have eq : (fun t => M r e (a t) (b t)) =ᶠ[𝓝 1] b := by
      filter_upwards [(hb.continuousAt.sub ha.continuousAt).eventually
        (lt_mem_nhds (lt_of_not_ge h₁))] with t ht
      change e.val < b t - a t at ht
      exact ((h.2.2.2.2 _ _).2.2.1 (by linarith [neg_le_abs (a t - b t)])).trans
        (max_eq_right (by linarith [e.property]))
    rw [eq.deriv_eq, hb.deriv]
    exact hv (by linarith [e.property])

variable {k q : ℕ} [NeZero k] [NeZero q]
    (r : DRound.Rounding) (e : Width) (z : HandleData.V q)

theorem levelContinuous : Continuous (level (k := k) r e z) := by
  apply (r e.val e.property).choose_spec.2.2.2.1.continuous.comp
    (f := fun x : Space k => (-x.2, P (x.1,x.2,z)))
  unfold P Y
  dsimp
  fun_prop

private theorem bounds (x : Space k) (hx : x ∈ B r e z) :
    0 ≤ x.2 ∧ P (x.1,x.2,z) ≤ 0 := by
  have h := max_le_iff.mp (((r e.val e.property).choose_spec.2.2.2.2
    (-x.2) (P (x.1,x.2,z))).1.trans hx.2)
  exact ⟨neg_nonpos.mp h.1,h.2⟩

private theorem contY : Continuous (fun x : Space k => Y (x.1,x.2,z)) := by
  unfold Y
  dsimp
  fun_prop

theorem compact : IsCompact (B (k := k) r e z) := by
  have hc : IsClosed (B (k := k) r e z) :=
    (isClosed_le (contY z) continuous_const).inter
      (isClosed_le (levelContinuous r e z) continuous_const)
  apply (isCompact_closedBall (0 : Space k) 3).of_isClosed_subset hc
  intro x hx
  have h := (bounds r e z x hx).1
  have hy : ‖x.1‖ ^ 2 + x.2 ≤ 3 := hx.1
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs, abs_of_nonneg h]
  constructor <;> nlinarith [sq_nonneg ‖x.1‖]

theorem center (he : e.val < 1/4) : ((0,1) : Space k) ∈ interior (B r e z) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hy : Y ((0 : HandleData.V k),1,z) < 3 := by norm_num [Y]
  have hh : level r e z ((0,1) : Space k) < 0 := by
    apply lt_of_le_of_lt ((r e.val e.property).choose_spec.2.2.2.2 (-1)
      (P ((0 : HandleData.V k),1,z))).2.1
    rw [max_eq_left (by norm_num [P,Y]; nlinarith [sq_nonneg ‖z‖])]
    linarith
  filter_upwards [((contY (k := k) z).continuousAt (x := (0,1))).eventually
    (gt_mem_nhds hy), (levelContinuous r e z).continuousAt.eventually
    (gt_mem_nhds hh)] with x h₁ h₂
  exact ⟨le_of_lt h₁,le_of_lt h₂⟩

private theorem pDeriv (x : Space k) :
    HasDerivAt (fun t => let y := ray (x.1,x.2-1) t; P (y.1,y.2,z))
      (2 * (3 - Y (x.1,x.2,z)) * (Y (x.1,x.2,z) + ‖x.1‖^2 - 1)) 1 := by
  have i := hasDerivAt_id' (1 : ℝ)
  have d := ((((((i.pow 2).mul_const (‖x.1‖^2)).add
    ((i.mul_const (x.2-1)).const_add 1)).sub_const 3).pow 2).const_sub 1).sub_const (‖z‖^2)
  convert d using 1
  · ext t
    simp [P,Y,ray,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  · simp [Y]
    ring

theorem basic : Basic := by
  intro k q _ _ r e he z hz
  refine ⟨compact r e z, center r e z he, ?_⟩
  intro x hx
  have hp := (bounds r e z x hx).2
  have hy : Y (x.1,x.2,z) < 3 := by
    apply lt_of_le_of_ne hx.1
    intro eq
    unfold P at hp
    rw [eq] at hp
    dsimp at hp
    nlinarith [norm_nonneg z]
  refine ⟨hy, fun h => ?_⟩
  have hm := ((r e.val e.property).choose_spec.2.2.2.2 (-x.2) (P (x.1,x.2,z))).2.1
  change level r e z x ≤ _ at hm
  rw [h] at hm
  have ha := (((hasDerivAt_id' (1 : ℝ)).mul_const (x.2-1)).const_add 1).neg
  apply maxPos r e ha (pDeriv z x)
  · simp only [Pi.neg_apply, ray, one_smul, one_mul, add_sub_cancel]
    intro hw
    rcases le_total (-x.2) (P (x.1,x.2,z)) with w|w
    · rw [max_eq_right w] at hm
      linarith
    · rw [max_eq_left w] at hm
      linarith
  · simp only [Pi.neg_apply, ray, one_smul, one_mul, add_sub_cancel]
    intro hw
    have low : -1/2 < P (x.1,x.2,z) := by
      rcases le_total (-x.2) (P (x.1,x.2,z)) with w|w
      · rw [max_eq_right w] at hm
        linarith
      · rw [max_eq_left w] at hm
        linarith
    apply mul_pos (mul_pos (by norm_num) (sub_pos.mpr hy))
    unfold P at low
    dsimp only at low
    nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖x.1‖, sq_nonneg (Y (x.1,x.2,z)-1)]

variable (he : e.val < 1/4) (hz : ‖z‖ < 1/3)
include he hz

private theorem strictInside (x : Space k) (hx : x ∈ B r e z)
    (h : level r e z x < 0) : x ∈ interior (B r e z) := by
  have hy := ((basic k q r e he z hz).2.2 x hx).1
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(contY z).continuousAt.eventually (gt_mem_nhds hy),
    (levelContinuous r e z).continuousAt.eventually (gt_mem_nhds h)] with y a b
  exact ⟨le_of_lt a,le_of_lt b⟩

private theorem crossing (x : Space k) (hx : x ∈ B r e z) (h : level r e z x = 0) :
    (∀ᶠ t in 𝓝[<] (1 : ℝ), ray (x.1,x.2-1) t ∈ B r e z) ∧
    (∀ᶠ t in 𝓝[>] (1 : ℝ), ray (x.1,x.2-1) t ∉ B r e z) := by
  let f := fun t => level r e z (ray (x.1,x.2-1) t)
  obtain ⟨hy,hd⟩ := (basic k q r e he z hz).2.2 x hx
  have d : 0 < deriv f 1 := hd h
  obtain ⟨l,u⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp
    (differentiableAt_of_deriv_ne_zero d.ne').hasDerivAt
  have eq : ray (x.1,x.2-1) 1 = x := by simp [ray]
  have hf : f 1 = 0 := by simp only [f,eq,h]
  constructor
  · have c : Continuous (ray (x.1,x.2-1)) := by unfold ray; fun_prop
    have cy := (contY z).continuousAt.comp (c.continuousAt (x := 1))
    have yy : Y ((ray (x.1,x.2-1) 1).1,(ray (x.1,x.2-1) 1).2,z) < 3 := eq.symm ▸ hy
    filter_upwards [l.eventually (lt_mem_nhds d), self_mem_nhdsWithin,
      (cy.eventually (gt_mem_nhds yy)).filter_mono nhdsWithin_le_nhds] with t ht hl ht'
    rw [slope_def_field,hf,sub_zero] at ht
    have hn : t - 1 < 0 := sub_neg.mpr hl
    have hn' : f t < 0 := ((div_pos_iff.mp ht).resolve_left (fun p => hn.not_gt p.2)).1
    exact ⟨le_of_lt ht', hn'.le⟩
  · filter_upwards [u.eventually (lt_mem_nhds d), self_mem_nhdsWithin] with t ht hu
    rw [slope_def_field,hf,sub_zero] at ht
    exact fun hm => (not_le.mpr ((div_pos_iff_of_pos_right (sub_pos.mpr hu)).mp ht)) hm.2

theorem frontier_eq :
    frontier (B (k := k) r e z) = {x | Y (x.1,x.2,z) ≤ 3 ∧ level r e z x = 0} := by
  rw [frontier, (compact r e z).isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    exact ⟨hx.1, (show level r e z x ≤ 0 from hx.2).eq_or_lt.resolve_right
      (fun h => hn (strictInside r e z he hz x hx h))⟩
  · rintro ⟨hy,h⟩
    have hx : x ∈ B r e z := ⟨hy,h.le⟩
    refine ⟨hx,fun hi => ?_⟩
    have c : Continuous (ray (x.1,x.2-1)) := by unfold ray; fun_prop
    have h' : ray (x.1,x.2-1) 1 ∈ interior (B r e z) := by simpa [ray] using hi
    obtain ⟨t,hn,ht⟩ := ((crossing r e z he hz x hx h).2.and
      ((c.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h')).filter_mono
        nhdsWithin_le_nhds)).exists
    exact hn ht

omit he hz [NeZero k] in
private theorem rescale (v : Space k) (a t : ℝ) :
    ray ((ray v a).1,(ray v a).2-1) t = ray v (t*a) := by
  simp [ray,smul_smul,mul_assoc]

private theorem down (v : Space k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : ray v b ∈ B r e z) : ray v a ∈ B r e z := by
  have c : Continuous (ray v) := by unfold ray; fun_prop
  obtain ⟨m,⟨⟨am,mb⟩,hm⟩,hmin⟩ := (isCompact_Icc.inter_right
    ((compact (k := k) r e z).isClosed.preimage c)).exists_isMinOn
      ⟨b,⟨hab,le_rfl⟩,hb⟩ continuous_id.continuousOn
  change ray v m ∈ B r e z at hm
  rcases am.eq_or_lt with eq|lt
  · exact eq.symm ▸ hm
  have mp := ha.trans_lt lt
  have ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ray v (t*m) ∈ B r e z := by
    rcases (show level r e z (ray v m) ≤ 0 from hm.2).eq_or_lt with eq|h
    · simpa only [rescale] using (crossing r e z he hz _ hm eq).1
    have hi := strictInside r e z he hz _ hm h
    have ct : Continuous (fun t => ray v (t*m)) := c.comp (continuous_id.mul continuous_const)
    have h' : ray v (1*m) ∈ interior (B r e z) := by simpa using hi
    exact (ct.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h')).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨t,ht,hl,hu⟩ := (ev.and (((lt_mem_nhds ((div_lt_one mp).mpr lt)).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 from self_mem_nhdsWithin))).exists
  have tm := mul_lt_of_lt_one_left mp hu
  exact False.elim (tm.not_ge (hmin (show t*m ∈ Icc a b ∩ ray v ⁻¹' B r e z from
    ⟨⟨((div_lt_iff₀ mp).mp hl).le,tm.le.trans mb⟩,ht⟩)))

omit he hz in
def radius (v : Space k) := sSup {t : ℝ | ray v t ∈ B r e z}

theorem graphNear (v : Space k) (hv : 1/2 < sq v) :
    0 < radius r e z v ∧ ∀ t : ℝ, 0 ≤ t →
    (ray v t ∈ B r e z ↔ t ≤ radius r e z v) ∧
    (ray v t ∈ frontier (B r e z) ↔ t = radius r e z v) := by
  let s := {t : ℝ | ray v t ∈ B r e z}
  let R := radius r e z v
  have c : Continuous (ray v) := by unfold ray; fun_prop
  have hi : ray v 0 ∈ interior (B r e z) := by simpa [ray] using center (k := k) r e z he
  obtain ⟨a,ha,ha'⟩ := ((c.continuousAt.eventually
    (mem_interior_iff_mem_nhds.mp hi) |>.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have bd : BddAbove s := by
    have cf : Continuous (fun x : Space k => ‖x.1‖^2 + (x.2-1)^2) := by fun_prop
    obtain ⟨b,hb⟩ := (compact r e z).bddAbove_image cf.continuousOn
    refine ⟨2*b+1, ?_⟩
    intro t ht
    have h := hb (mem_image_of_mem _ (show ray v t ∈ B r e z from ht))
    simp only [ray,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,add_sub_cancel_left] at h
    unfold sq at hv
    nlinarith [mul_le_mul_of_nonneg_left hv.le (sq_nonneg t), sq_nonneg (t-1)]
  have up : ∀ {t}, ray v t ∈ B r e z → t ≤ R := fun h => le_csSup bd h
  have rp := ha'.trans_le (up ha)
  have hr : ray v R ∈ B r e z :=
    ((compact r e z).isClosed.preimage c).csSup_mem ⟨a,ha⟩ bd
  have fr : ray v R ∈ frontier (B r e z) := by
    refine ⟨subset_closure hr,fun hin => ?_⟩
    obtain ⟨t,ht,hu⟩ := ((c.continuousAt.eventually
      (mem_interior_iff_mem_nhds.mp hin) |>.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in 𝓝[>] R, R < t from self_mem_nhdsWithin)).exists
    exact hu.not_ge (up ht)
  refine ⟨rp, fun t ht => ⟨⟨fun h => up h,fun h => down r e z he hz v ht h hr⟩,
    ⟨?_,fun eq => eq.symm ▸ fr⟩⟩⟩
  intro hf
  have tp : 0 < t := ht.lt_of_ne (by rintro rfl; exact hf.2 hi)
  rw [frontier_eq r e z he hz] at hf
  have hm : ray v t ∈ B r e z := ⟨hf.1,hf.2.le⟩
  apply (up hm).eq_or_lt.resolve_right
  intro lt
  have ev := (crossing r e z he hz _ hm hf.2).2
  obtain ⟨u,hu,hl,hh⟩ := (ev.and ((show ∀ᶠ u in 𝓝[>] (1 : ℝ), 1 < u from
    self_mem_nhdsWithin).and ((gt_mem_nhds ((one_lt_div tp).mpr lt)).filter_mono
      nhdsWithin_le_nhds))).exists
  rw [rescale] at hu
  exact hu (down r e z he hz v (mul_nonneg (by linarith) ht) ((lt_div_iff₀ tp).mp hh).le hr)

theorem graph : Graph r e z (radius (k := k) r e z) :=
  ⟨frontier_eq r e z he hz, fun v hv => graphNear r e z he hz v (by rw [hv]; norm_num)⟩

omit he hz in
theorem scalarImplicit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} {p : E} {a : ℝ}
    (h : ContDiffAt ℝ ∞ f (p,a)) (d : deriv (fun t => f (p,t)) a ≠ 0) :
    ∃ g : E → ℝ, g p = a ∧ ContDiffAt ℝ ∞ g p ∧ ∀ᶠ x in 𝓝 p, f (x,g x) = f (p,a) := by
  let L := (fderiv ℝ f (p,a)).comp (ContinuousLinearMap.inr ℝ E ℝ)
  have hd : HasDerivAt (fun t => f (p,t)) (L 1) a := by
    have i : HasFDerivAt (fun t : ℝ => (p,t)) (ContinuousLinearMap.inr ℝ E ℝ) a :=
      (hasFDerivAt_const (𝕜 := ℝ) p a).prodMk (hasFDerivAt_id _)
    exact ((h.differentiableAt (by simp)).hasFDerivAt.comp a i).hasDerivAt
  rw [hd.deriv] at d
  have inv : L.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (L 1) d), ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change L 1 * t = L t
    simpa [mul_comm] using (L.map_smul t (1 : ℝ)).symm
  have pn : (∞ : ℕ∞ω) ≠ 0 := by simp
  exact ⟨_, h.implicitFunction_apply_self pn inv, h.contDiffAt_implicitFunction pn inv,
    h.eventually_apply_implicitFunction pn inv⟩

omit he hz in
theorem smoothLevel : ContDiff ℝ ∞ (Function.uncurry (level (k := k) (q := q) r e)) := by
  apply (r e.val e.property).choose_spec.2.2.2.1.comp
    (f := fun p : HandleData.V q × Space k => (-p.2.2, P (p.2.1,p.2.2,p.1)))
  unfold P Y
  dsimp
  have h₁ := (contDiff_fst.comp contDiff_snd :
    ContDiff ℝ ∞ (fun p : HandleData.V q × Space k => p.2.1)).norm_sq ℝ
  have h₂ := (contDiff_fst : ContDiff ℝ ∞
    (fun p : HandleData.V q × Space k => p.1)).norm_sq ℝ
  fun_prop

theorem smoothRadius (v : Space k) (hv : sq v = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (radius r e)) (z,v) := by
  let R := radius r e z v
  let p := (z,v)
  let x := ray v R
  have gr := (graph r e z he hz).2 v hv
  have rp : 0 < R := gr.1
  have hf : x ∈ frontier (B r e z) := (gr.2 R rp.le).2.mpr rfl
  rw [frontier_eq r e z he hz] at hf
  have hm : x ∈ B r e z := ⟨hf.1,hf.2.le⟩
  obtain ⟨hy,hd⟩ := (basic k q r e he z hz).2.2 x hm
  let f := fun w : (HandleData.V q × Space k) × ℝ =>
    level r e w.1.1 (ray w.1.2 (w.2 * R))
  have cf : ContDiff ℝ ∞ f := by
    apply (smoothLevel (k := k) (q := q) r e).comp
      (f := fun w : (HandleData.V q × Space k) × ℝ => (w.1.1,ray w.1.2 (w.2 * R)))
    unfold ray
    fun_prop
  have d : 0 < deriv (fun t => f (p,t)) 1 := by
    simpa only [x,rescale] using hd hf.2
  obtain ⟨g,hg,cg,eg⟩ := scalarImplicit cf.contDiffAt d.ne'
  apply (cg.mul (contDiffAt_const (c := R))).congr_of_eventuallyEq
  have cy : ContinuousAt (fun w : HandleData.V q × Space k =>
      Y ((ray w.2 (g w * R)).1,(ray w.2 (g w * R)).2,w.1)) p := by
    have := cg.continuousAt
    unfold Y ray
    dsimp
    fun_prop
  have y0 : Y ((ray p.2 (g p * R)).1,(ray p.2 (g p * R)).2,p.1) < 3 := by
    rw [hg,one_mul]; exact hy
  have cv : Continuous (fun w : HandleData.V q × Space k => sq w.2) := by
    unfold sq
    fun_prop
  have vv : 1/2 < sq p.2 := by change 1/2 < sq v; rw [hv]; norm_num
  have gp : 0 < g p := by rw [hg]; norm_num
  have cz : Continuous (fun w : HandleData.V q × Space k => ‖w.1‖) := by fun_prop
  filter_upwards [eg,cy.eventually (gt_mem_nhds y0),cv.continuousAt.eventually (lt_mem_nhds vv),
    cg.continuousAt.eventually (lt_mem_nhds gp),cz.continuousAt.eventually
      (gt_mem_nhds (show ‖p.1‖ < 1/3 from hz))] with w hw yw vw gw zw
  symm
  apply ((graphNear r e w.1 he zw w.2 vw).2 (g w * R) (mul_pos gw rp).le).2.mp
  rw [frontier_eq r e w.1 he zw]
  refine ⟨le_of_lt yw,hw.trans ?_⟩
  change level r e z (ray v (1*R)) = 0
  rw [one_mul]
  exact hf.2

theorem freeFace (x : Space k) (hx : x ∈ frontier (B r e z))
    (hl : longitude z x ≤ -e.val) : P (x.1,x.2,z) = 0 := by
  rw [frontier_eq r e z he hz] at hx
  unfold longitude at hl
  have eq := ((r e.val e.property).choose_spec.2.2.2.2 (-x.2) (P (x.1,x.2,z))).2.2.1
    (by linarith [neg_le_abs (-x.2 - P (x.1,x.2,z))])
  rw [max_eq_right (by linarith [e.property])] at eq
  exact eq.symm.trans hx.2

theorem flatDisk (σ : ℝ) (hs : e.val < σ) :
    {x ∈ frontier (B (k := k) r e z) | σ ≤ longitude z x} =
    {x | x.2 = 0 ∧ ‖x.1‖ ^ 2 ≤ 3 - Real.sqrt (1 + σ - ‖z‖ ^ 2)} := by
  rw [frontier_eq r e z he hz]
  ext x
  have eq := ((r e.val e.property).choose_spec.2.2.2.2 (-x.2) (P (x.1,x.2,z))).2.2.1
  have sp := e.property.trans hs
  constructor
  · rintro ⟨⟨hy,hh⟩,hl⟩
    unfold longitude at hl
    specialize eq ((hs.le.trans hl).trans (le_abs_self _))
    rw [max_eq_left (by linarith)] at eq
    have h0 := neg_eq_zero.mp (eq.symm.trans hh)
    refine ⟨h0, ?_⟩
    simp only [P,Y,h0,add_zero] at hl hy
    have hsq : 1 + σ - ‖z‖ ^ 2 ≤ (3 - ‖x.1‖ ^ 2)^2 := by linarith
    linarith [(Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hy,hsq⟩)]
  · rintro ⟨h0,hu⟩
    have hy : Y (x.1,x.2,z) ≤ 3 := by
      simp only [Y,h0,add_zero]
      linarith [Real.sqrt_nonneg (1 + σ - ‖z‖ ^ 2)]
    have hl : σ ≤ -x.2 - P (x.1,x.2,z) := by
      have hsq := (Real.sqrt_le_iff.mp
        (show Real.sqrt (1 + σ - ‖z‖ ^ 2) ≤ 3 - ‖x.1‖^2 by linarith)).2
      simp only [P,Y,h0,add_zero]
      linarith
    specialize eq ((hs.le.trans hl).trans (le_abs_self _))
    rw [max_eq_left (by linarith)] at eq
    exact ⟨⟨hy,eq.trans (by rw [h0,neg_zero])⟩,hl⟩


theorem radiusLower (v : Space k) (hv : sq v = 1) : 1/3 ≤ radius r e z v := by
  apply (((graph r e z he hz).2 v hv).2 (1/3) (by norm_num)).1.mp
  have hv' : -1 ≤ v.2 ∧ v.2 ≤ 1 := by
    unfold sq at hv
    constructor <;> nlinarith [sq_nonneg ‖v.1‖]
  let x := ray v (1/3)
  have y : Y (x.1,x.2,z) ≤ 3/2 := by
    simp [x,ray,Y,norm_smul,mul_pow]
    unfold sq at hv
    nlinarith [sq_nonneg v.2]
  refine ⟨y.trans (by norm_num), ?_⟩
  apply le_trans ((r e.val e.property).choose_spec.2.2.2.2 (-x.2) (P (x.1,x.2,z))).2.1
  rw [← le_sub_iff_add_le, max_le_iff]
  constructor
  · change -(1 + 1/3*v.2) ≤ _
    linarith
  · unfold P
    dsimp only
    nlinarith [sq_nonneg ‖z‖,sq_nonneg (Y (x.1,x.2,z)-3/2)]

omit he hz
def stretch (R t : ℝ) := t/4 + (R-1/4)*Real.smoothTransition (3*t-1)
def shrink (R : ℝ) := Function.invFun (stretch R)

theorem stretchMono {R : ℝ} (h : 1/4 ≤ R) : StrictMono (stretch R) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le (by linarith : a/4 < b/4)
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (show 3*a-1 ≤ 3*b-1 by linarith)) (sub_nonneg.mpr h))

theorem stretchOnto {R : ℝ} (h : 1/4 ≤ R) : Function.Surjective (stretch R) := by
  intro y
  have c : Continuous (stretch R) := by unfold stretch; fun_prop
  have l : stretch R (4*(y-R)) ≤ y := by
    unfold stretch
    nlinarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (3*(4*(y-R))-1))
      (sub_nonneg.mpr h)]
  have u : y ≤ stretch R (4*y) := by
    unfold stretch
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg (3*(4*y)-1))]
  obtain ⟨t,_,eq⟩ := intermediate_value_Icc (show 4*(y-R) ≤ 4*y by linarith)
    c.continuousOn (show y ∈ Icc _ _ from ⟨l,u⟩)
  exact ⟨t,eq⟩

theorem shrinkStretch {R : ℝ} (h : 1/4 ≤ R) (t : ℝ) : shrink R (stretch R t) = t :=
  Function.leftInverse_invFun (stretchMono h).injective t

theorem stretchShrink {R : ℝ} (h : 1/4 ≤ R) (t : ℝ) : stretch R (shrink R t) = t :=
  Function.rightInverse_invFun (stretchOnto h) t

theorem smoothShrink {R : ℝ} (h : 1/4 < R) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry shrink) (R,t) := by
  let f := fun w : (ℝ × ℝ) × ℝ => stretch w.1.1 w.2 - w.1.2
  let a := shrink R t
  have cf : ContDiff ℝ ∞ f := by unfold f stretch; fun_prop
  have d : 0 < deriv (fun s => f ((R,t),s)) a := by
    let g := fun s : ℝ => Real.smoothTransition (3*s-1)
    have m : Monotone g := fun x y hxy => Real.smoothTransition.monotone
      (show 3*x-1 ≤ 3*y-1 by linarith)
    have dg : DifferentiableAt ℝ g a := by unfold g; fun_prop
    have dd := ((((hasDerivAt_id' a).div_const 4).add
      (dg.hasDerivAt.const_mul (R-1/4))).sub_const t)
    change 0 < deriv (fun s => s/4 + (R-1/4)*g s - t) a
    simp only [Pi.add_apply] at dd
    rw [dd.deriv]
    linarith [mul_nonneg (sub_nonneg.mpr h.le) (m.deriv_nonneg (x := a))]
  obtain ⟨g,_,cg,eg⟩ := scalarImplicit cf.contDiffAt d.ne'
  apply cg.congr_of_eventuallyEq
  filter_upwards [eg,continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with w hw hR
  change stretch w.1 (g w) - w.2 = stretch R (shrink R t) - t at hw
  rw [stretchShrink h.le,sub_self,sub_eq_zero] at hw
  exact (stretchMono (le_of_lt hR)).injective ((stretchShrink (le_of_lt hR) w.2).trans hw.symm)

def len (x : Space k) := Real.sqrt (sq x)
def unit (x : Space k) := (len x)⁻¹ • x

omit [NeZero k] in
theorem sq_smul (v : Space k) (t : ℝ) : sq (t • v) = t^2 * sq v := by
  simp [sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]

omit [NeZero k] in
theorem len_sq (v : Space k) : len v ^ 2 = sq v :=
  Real.sq_sqrt (by unfold sq; positivity)

omit [NeZero k] in
theorem len_pos {v : Space k} (h : v ≠ 0) : 0 < len v := by
  apply Real.sqrt_pos.mpr
  unfold sq
  by_contra! hn
  have a : ‖v.1‖ = 0 := by nlinarith [sq_nonneg v.2]
  have b : v.2 = 0 := by nlinarith [sq_nonneg ‖v.1‖]
  exact h (Prod.ext (norm_eq_zero.mp a) b)

omit [NeZero k] in
theorem unit_sq {v : Space k} (h : v ≠ 0) : sq (unit v) = 1 := by
  rw [unit,sq_smul,← len_sq,← mul_pow,inv_mul_cancel₀ (len_pos h).ne',one_pow]

omit [NeZero k] in
theorem decompose {v : Space k} (h : v ≠ 0) : len v • unit v = v := by
  rw [unit,smul_smul,mul_inv_cancel₀ (len_pos h).ne',one_smul]

def liftRadius (f : ℝ → ℝ → ℝ) (v : Space k) : Space k :=
  f (radius r e z (unit v)) (len v) • unit v

theorem lift_zero (f : ℝ → ℝ → ℝ) : liftRadius (k := k) r e z f 0 = 0 := by
  simp [liftRadius,unit]

theorem lift_ray (f : ℝ → ℝ → ℝ) (v : Space k) (hv : sq v = 1) {t : ℝ} (ht : 0 < t) :
    liftRadius r e z f (t • v) = f (radius r e z v) t • v := by
  have l : len (t • v) = t := by rw [len,sq_smul,hv,mul_one,Real.sqrt_sq ht.le]
  have u : unit (t • v) = v := by rw [unit,l,inv_smul_smul₀ ht.ne']
  rw [liftRadius,u,l]

omit [NeZero k] in
theorem smoothSq : ContDiff ℝ ∞ (sq (k := k)) := by
  exact ((contDiff_fst : ContDiff ℝ ∞ (fun x : Space k => x.1)).norm_sq ℝ).add
    (contDiff_snd.pow 2)

include he hz
theorem smoothLift (f : ℝ → ℝ → ℝ)
    (cf : ∀ R t : ℝ, 1/4 < R → ContDiffAt ℝ ∞ (Function.uncurry f) (R,t))
    (c : ℝ) (hc : ∀ R t : ℝ, 1/4 < R → t < 1/12 → f R t = c*t)
    (v : Space k) :
    ContDiffAt ℝ ∞ (fun p : HandleData.V q × Space k => liftRadius r e p.1 f p.2) (z,v) := by
  by_cases h : v = 0
  · subst v
    have cl : Continuous (fun p : HandleData.V q × Space k => len p.2) :=
      (smoothSq.continuous.comp continuous_snd).sqrt
    have cz : Continuous (fun p : HandleData.V q × Space k => ‖p.1‖) := by fun_prop
    apply (show ContDiff ℝ ∞ (fun p : HandleData.V q × Space k => c • p.2) by
      fun_prop).contDiffAt.congr_of_eventuallyEq
    filter_upwards [cl.continuousAt.eventually (gt_mem_nhds
      (show len (0 : Space k) < 1/12 by norm_num [len,sq])),
      cz.continuousAt.eventually (gt_mem_nhds hz)] with p hp hz'
    by_cases h0 : p.2 = 0
    · rw [h0,lift_zero,smul_zero]
    have lr := radiusLower r e p.1 he hz' _ (unit_sq h0)
    rw [liftRadius,hc _ _ (by linarith) hp,mul_smul,decompose h0]
  have cl : ContDiffAt ℝ ∞ len v :=
    smoothSq.contDiffAt.sqrt (Real.sqrt_pos.mp (len_pos h)).ne'
  have cu : ContDiffAt ℝ ∞ unit v :=
    (cl.inv (len_pos h).ne').smul contDiffAt_id
  have u := cu.comp (z,v) contDiffAt_snd
  have cr := (smoothRadius r e z he hz _ (unit_sq h)).comp (z,v)
    (contDiffAt_fst.prodMk u)
  have lr := radiusLower r e z he hz _ (unit_sq h)
  exact ((cf _ _ (show 1/4 < radius r e z (unit v) by linarith)).comp (z,v)
    (cr.prodMk (cl.comp (z,v) contDiffAt_snd))).smul u

omit he hz
theorem stretchSmall (R t : ℝ) (h : t < 1/3) : stretch R t = (1/4)*t := by
  rw [stretch, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

@[simp] theorem stretchZero (R : ℝ) : stretch R 0 = 0 := by
  rw [stretchSmall _ _ (by norm_num),mul_zero]

@[simp] theorem stretchOne (R : ℝ) : stretch R 1 = R := by
  rw [stretch,Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

omit [NeZero k] in
theorem ray_add (v : Space k) (t : ℝ) : t • v + ((0,1) : Space k) = ray v t := by
  apply Prod.ext <;> simp [ray,add_comm]

include he hz
theorem forward (v : Space k) :
    liftRadius r e z shrink (liftRadius r e z stretch v) = v ∧
    (liftRadius r e z stretch v + ((0,1) : Space k) ∈ B r e z ↔ sq v ≤ 1) := by
  by_cases h : v = 0
  · subst v
    simp [lift_zero,interior_subset (center (k := k) r e z he),sq]
  have u := unit_sq h
  have lr := radiusLower r e z he hz _ u
  have l : 1/4 ≤ radius r e z (unit v) := by linarith
  have hp : 0 < stretch (radius r e z (unit v)) (len v) := by
    simpa using stretchMono l (len_pos h)
  have eq := lift_ray r e z stretch _ u (len_pos h)
  rw [decompose h] at eq
  rw [eq,lift_ray r e z shrink _ u hp, shrinkStretch l,decompose h,ray_add,
    (((graph r e z he hz).2 _ u).2 _ hp.le).1]
  refine ⟨rfl,?_⟩
  have iff := (stretchMono l).le_iff_le (a := len v) (b := 1)
  rw [stretchOne] at iff
  rw [iff,← len_sq]
  constructor <;> intro hh <;> nlinarith [len_pos h]

theorem backward (v : Space k) :
    liftRadius r e z stretch (liftRadius r e z shrink v) = v := by
  by_cases h : v = 0
  · simp [h,lift_zero]
  have u := unit_sq h
  have lr := radiusLower r e z he hz _ u
  have l : 1/4 ≤ radius r e z (unit v) := by linarith
  have hp : 0 < shrink (radius r e z (unit v)) (len v) := by
    apply (stretchMono l).lt_iff_lt.mp
    rw [stretchZero,stretchShrink l]
    exact len_pos h
  have eq := lift_ray r e z shrink _ u (len_pos h)
  rw [decompose h] at eq
  rw [eq,lift_ray r e z stretch _ u hp,stretchShrink l,decompose h]

omit hz in
theorem extension : Extension r e (radius (k := k) (q := q) r e) := by
  let o : Space k := (0,1)
  refine ⟨fun z v => liftRadius r e z stretch v + o,
    fun z x => liftRadius r e z shrink (x-o), fun z hz => ?_⟩
  refine ⟨fun v hv => (forward r e z he hz v).2.mpr hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply (forward r e z he hz (liftRadius r e z shrink (x-o))).2.mp
    rw [backward r e z he hz, sub_add_cancel]
    exact hx
  · intro v _
    refine ⟨by dsimp only; rw [add_sub_cancel_right]; exact (forward r e z he hz v).1, ?_⟩
    have cf : ContDiff ℝ ∞ (Function.uncurry stretch) := by
      unfold Function.uncurry stretch
      fun_prop
    exact (smoothLift r e z he hz stretch (fun _ _ _ => cf.contDiffAt)
      (1/4) (fun R t _ ht => stretchSmall R t (by linarith)) v).add contDiffAt_const
  · intro x _
    refine ⟨by dsimp only; rw [backward r e z he hz,sub_add_cancel],?_⟩
    have cs := smoothLift r e z he hz shrink (fun _ t h => smoothShrink h t)
      4 (fun R t h ht => by
        apply (stretchMono h.le).injective
        rw [stretchShrink h.le,stretchSmall _ _ (by linarith)]
        ring) (x-o)
    exact cs.comp (z,x) (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  · dsimp only [o]; rw [lift_zero,zero_add]
  · intro v hv
    have eq := lift_ray r e z stretch v hv (show (0 : ℝ) < 1 by norm_num)
    rw [one_smul,stretchOne] at eq
    dsimp only [o]
    rw [eq,ray_add]


omit he hz
open Real

def curve (θ : HandleData.V k) (x u : ℝ → ℝ) (a : ℝ) : Space k :=
  (x a • θ,1+u a)

private theorem curveP (θ : HandleData.V k) (hθ : ‖θ‖ = 1)
    {x u : ℝ → ℝ} {a X U : ℝ} (dx : HasDerivAt x X a) (du : HasDerivAt u U a) :
    HasDerivAt (fun t => P ((curve θ x u t).1,(curve θ x u t).2,z))
      (2*(3 - Y ((curve θ x u a).1,(curve θ x u a).2,z))*(2*x a*X + U)) a := by
  have d := (((((dx.pow 2).add (du.const_add 1)).sub_const 3).pow 2).const_sub 1).sub_const
    (‖z‖^2)
  convert d using 1
  · ext t
    simp [curve,P,Y,norm_smul,hθ,Real.norm_eq_abs,sq_abs]
  · simp [curve,Y,norm_smul,hθ,Real.norm_eq_abs,sq_abs]
    ring

def mix (w A D : ℝ) := (A + D + w*(A-D))/2

private theorem curveDeriv (θ : HandleData.V k) (hθ : ‖θ‖ = 1)
    {x u : ℝ → ℝ} {a X U : ℝ} (dx : HasDerivAt x X a) (du : HasDerivAt u U a) :
    let p := curve θ x u a
    let w := deriv (r e.val e.property).choose (longitude z p)
    let D := 2*(3-Y (p.1,p.2,z))*(2*x a*X + U)
    HasDerivAt (fun t => level r e z (curve θ x u t)) (mix w (-U) D) a ∧
    HasDerivAt (fun t => longitude z (curve θ x u t)) (-U-D) a := by
  have db := curveP z θ hθ dx du
  have da := (du.const_add 1).neg
  have dl := da.sub db
  have d := ((r e.val e.property).choose_spec.1.differentiable (by simp)
    (longitude z (curve θ x u a))).hasDerivAt
  exact ⟨((da.add db).add (d.comp a dl)).div_const 2,dl⟩

private theorem detSign {x u X U C w : ℝ}
    (hc : 0 < C) (hx : 0 < x) (ho : 0 < u*X-x*U)
    (hr : 0 < mix w (-u) (C*(2*x*x+u)))
    (ht : mix w (-U) (C*(2*x*X+U)) = 0) : 0 < -U-C*(2*x*X+U) := by
  apply pos_of_mul_pos_right _ hr.le
  have h : (-U-C*(2*x*X+U))*mix w (-u) (C*(2*x*x+u)) -
      (-u-C*(2*x*x+u))*mix w (-U) (C*(2*x*X+U)) = 2*C*x*(u*X-x*U) := by
    unfold mix
    ring
  rw [ht,mul_zero,sub_zero] at h
  rw [mul_comm,h]
  positivity

omit [NeZero k] in
theorem meridian_sq (θ : HandleData.V k) (hθ : ‖θ‖ = 1) (a : ℝ) :
    sq (meridian θ a) = 1 := by
  simp [meridian,sq,norm_smul,hθ,Real.norm_eq_abs,sq_abs]

def edge (θ : HandleData.V k) (a : ℝ) :=
  ray (meridian θ a) (radius r e z (meridian θ a))

include he hz
theorem edgeMem (θ : HandleData.V k) (hθ : ‖θ‖ = 1) (a : ℝ) :
    edge r e z θ a ∈ frontier (B r e z) := by
  have g := (graph r e z he hz).2 _ (meridian_sq θ hθ a)
  exact (g.2 _ g.1.le).2.mpr rfl

private theorem radialMix (θ : HandleData.V k) (hθ : ‖θ‖ = 1)
    (x u : ℝ) (hf : (x • θ,1+u) ∈ frontier (B r e z)) :
    0 < mix (deriv (r e.val e.property).choose (longitude z (x • θ,1+u))) (-u)
      (2*(3-Y (x • θ,1+u,z))*(2*x*x+u)) := by
  rw [frontier_eq r e z he hz] at hf
  have d := ((basic k q r e he z hz).2.2 (x • θ,1+u) ⟨hf.1,hf.2.le⟩).2 hf.2
  have h := (curveDeriv r e z θ hθ ((hasDerivAt_id' (1 : ℝ)).mul_const x)
    ((hasDerivAt_id' (1 : ℝ)).mul_const u)).1.deriv
  simp only [curve,one_mul] at h
  simp only [ray,add_sub_cancel_left,smul_smul] at d
  exact h ▸ d

theorem meridianRadius (θ : HandleData.V k) (hθ : ‖θ‖ = 1) :
    Differentiable ℝ (fun a => radius r e z (meridian θ a)) := by
  intro a
  have c : ContDiff ℝ ∞ (fun t => (z, meridian θ t)) := by unfold meridian; fun_prop
  exact ((smoothRadius r e z he hz _ (meridian_sq θ hθ a)).comp a c.contDiffAt).differentiableAt
    (by simp)

theorem longitudePos (θ : HandleData.V k) (hθ : ‖θ‖ = 1)
    (a : ℝ) (ha : a ∈ Ioo 0 π) :
    0 < deriv (fun t => longitude z (edge r e z θ t)) a := by
  let R := fun t => radius r e z (meridian θ t)
  let x := fun t => R t * sin t
  let u := fun t => R t * cos t
  have d : HasDerivAt R (deriv R a) a := (meridianRadius r e z he hz θ hθ a).hasDerivAt
  have dx := d.mul (hasDerivAt_sin a)
  have du := d.mul (hasDerivAt_cos a)
  have eq : edge r e z θ = curve θ x u := by
    ext t <;> simp [edge,curve,x,u,R,ray,meridian,smul_smul]
  have hf : ∀ t, curve θ x u t ∈ frontier (B r e z) := by
    rw [← eq]; exact edgeMem r e z he hz θ hθ
  have ze : (fun t => level r e z (curve θ x u t)) = fun _ => 0 := by
    ext t
    have h := hf t
    rw [frontier_eq r e z he hz] at h
    exact h.2
  have cd := curveDeriv r e z θ hθ dx du
  have ht := cd.1.deriv.symm
  change _ = deriv (fun t => level r e z (curve θ x u t)) a at ht
  rw [ze,deriv_const] at ht
  have hm := hf a
  rw [frontier_eq r e z he hz] at hm
  have hy := ((basic k q r e he z hz).2.2 _ ⟨hm.1,hm.2.le⟩).1
  have rp : 0 < R a := ((graph r e z he hz).2 _ (meridian_sq θ hθ a)).1
  rw [eq]
  change 0 < deriv (fun t => longitude z (curve θ (R * sin) (R * cos) t)) a
  rw [cd.2.deriv]
  refine detSign (mul_pos (by norm_num) (sub_pos.mpr hy))
    (mul_pos rp (sin_pos_of_pos_of_lt_pi ha.1 ha.2)) ?_
    (radialMix r e z he hz θ hθ (x a) (u a) (hf a)) ht
  change 0 < R a * cos a * (deriv R a * sin a + R a * cos a) -
    R a * sin a * (deriv R a * cos a + R a * -sin a)
  nlinarith [mul_pos rp rp, congrArg (fun b => R a ^ 2 * b) (sin_sq_add_cos_sq a)]

theorem longitudeMono (θ : HandleData.V k) (hθ : ‖θ‖ = 1) :
    StrictMonoOn (fun t => longitude z (edge r e z θ t)) (Icc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · have cr := (meridianRadius r e z he hz θ hθ).continuous
    have ce : Continuous (edge r e z θ) := by
      have cm : Continuous (meridian θ) := by unfold meridian; fun_prop
      unfold edge ray
      fun_prop
    apply Continuous.continuousOn
    unfold longitude P Y
    dsimp
    fun_prop
  · rw [interior_Icc]
    exact longitudePos r e z he hz θ hθ

omit he hz
def cutRad (σ : ℝ) := √(3 - √(1 + σ - ‖z‖^2))
def angle (σ : ℝ) := π - arctan (cutRad z σ)

include hz
private theorem cutBounds {σ : ℝ} (hs : 0 < σ) (hu : σ < 1/4) :
    0 < 1 + σ - ‖z‖^2 ∧ 0 < 3 - √(1 + σ - ‖z‖^2) := by
  refine ⟨by nlinarith [norm_nonneg z], sub_pos.mpr ?_⟩
  apply (Real.sqrt_lt (by nlinarith [norm_nonneg z]) (by norm_num)).mpr
  nlinarith [sq_nonneg ‖z‖]

theorem smoothAngle {σ : ℝ} (hs : 0 < σ) (hu : σ < 1/4) :
    ContDiffAt ℝ ∞ (fun w => angle w σ) z := by
  obtain ⟨a,b⟩ := cutBounds z hz hs hu
  have c : ContDiff ℝ ∞ (fun w : HandleData.V q => 1 + σ - ‖w‖^2) :=
    contDiff_const.sub (contDiff_id.norm_sq ℝ)
  exact contDiffAt_const.sub ((contDiffAt_const.sub
    (c.contDiffAt.sqrt a.ne')).sqrt b.ne').arctan

include he
theorem edgeCut {σ : ℝ} (hs : e.val < σ) (hu : σ < 1/4)
    (θ : HandleData.V k) (hθ : ‖θ‖ = 1) :
    longitude z (edge r e z θ (angle z σ)) = σ := by
  obtain ⟨a,b⟩ := cutBounds z hz (e.property.trans hs) hu
  let d := cutRad z σ
  let t := √(1+d^2)
  have tp : 0 < t := by unfold t; positivity
  have ds : d^2 = 3 - √(1+σ-‖z‖^2) := Real.sq_sqrt b.le
  have eq : ray (meridian θ (angle z σ)) t = (d • θ,0) := by
    change (t • (sin (π - arctan d) • θ),1+t*cos (π-arctan d)) = _
    rw [sin_pi_sub,cos_pi_sub,sin_arctan,cos_arctan,smul_smul]
    change ((t*(d/t)) • θ,1+t * -(1/t)) = _
    rw [mul_div_cancel₀ _ tp.ne',mul_neg,mul_div_cancel₀ _ tp.ne',add_neg_cancel]
  have hf : (d • θ,(0 : ℝ)) ∈ frontier (B r e z) := by
    have hm : (d • θ,(0 : ℝ)) ∈ {x : Space k | x.2 = 0 ∧
        ‖x.1‖ ^ 2 ≤ 3 - √(1+σ-‖z‖^2)} := by
      exact ⟨rfl,by simp [norm_smul,hθ,Real.norm_eq_abs,sq_abs,ds]⟩
    rw [← flatDisk r e z he hz σ hs] at hm
    exact hm.1
  have hR := (((graph r e z he hz).2 _ (meridian_sq θ hθ (angle z σ))).2 t tp.le).2.mp
    (eq.symm ▸ hf)
  unfold edge
  rw [← hR,eq]
  simp [longitude,P,Y,norm_smul,hθ,Real.norm_eq_abs,sq_abs,ds]
  nlinarith [Real.sq_sqrt a.le]

theorem polar {σ : ℝ} (hs : e.val < σ) (hu : σ < 1/4) :
    Polar r e z (radius (k := k) r e z) σ (angle z σ) := by
  have ap : 0 < angle z σ := sub_pos.mpr
    ((arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos]))
  have al : angle z σ < π := sub_lt_self _ (arctan_pos.mpr
    (Real.sqrt_pos.mpr (cutBounds z hz (e.property.trans hs) hu).2))
  refine ⟨ap,al,flatDisk r e z he hz σ hs,freeFace r e z he hz,fun θ hθ => ?_⟩
  have eq := edgeCut r e z he hz hs hu θ hθ
  refine ⟨eq,fun a ha => ?_,fun a ha => longitudePos r e z he hz θ hθ a
    ⟨ha.1,ha.2.trans_lt al⟩⟩
  have iff := (longitudeMono r e z he hz θ hθ).le_iff_le ha
    (show angle z σ ∈ Icc 0 π from ⟨ap.le,al.le⟩)
  rw [eq] at iff
  exact iff

omit he hz in
theorem parametrization : Parametrization := by
  intro k q _ _ r e he
  exact ⟨radius r e,fun z hz => ⟨graph r e z he hz,smoothRadius r e z he hz⟩,
    extension r e he,fun σ hs hu => ⟨fun z => angle z σ,fun z hz =>
      ⟨smoothAngle z hz (e.property.trans hs) hu,polar r e z he hz hs hu⟩⟩⟩

end JointTopology.Radial
