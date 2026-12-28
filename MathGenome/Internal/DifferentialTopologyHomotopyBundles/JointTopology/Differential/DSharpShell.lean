import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSharpShell
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.BoundaryTangentFlow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.SharpShell
open SmoothManifolds MorseData HandleBlock Set TangentBundleData VectorFieldData
  BoundaryFlowData Filter Topology
open MaximalFlowData (CurveFamily flowDomain flow)
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M} {ε : ℝ}
  {L : LocalModel S f p k q} {F : CurveFamily M}
set_option maxHeartbeats 800000

private lemma decreasing {g : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt g v t) (hv : 0 < v) :
    ∀ᶠ s in 𝓝[>] (-t), g (-s) < g t := by
  have ht : Tendsto (fun s : ℝ => -s) (𝓝[>] (-t)) (𝓝[≠] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hneg : Tendsto (fun s : ℝ => -s) (𝓝[>] (-t)) (𝓝 (- -t)) := continuous_neg.continuousWithinAt
      rwa [neg_neg] at hneg
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ne_of_lt (neg_lt.mp (show -t < s from hs))
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp h).comp ht).eventually
    (lt_mem_nhds hv), self_mem_nhdsWithin] with s hs hst
  change 0 < slope g t (-s) at hs
  rw [slope_def_field] at hs
  change -t < s at hst
  rcases div_pos_iff.mp hs with h|h <;> linarith [h.1,h.2]

private lemma decay (hf : Continuous f) (A : Adapted L ε F) (C : Continuous (flow F))
    {x : M} (hx : f x ≤ f p + ε) {b : ℝ}
    (avoid : ∀ t ∈ Ico 0 b, F.curve x (-t) ∉ unionSet L ε) :
    ∀ t ∈ Icc 0 b, f (F.curve x (-t)) = f x - t := by
  obtain ⟨_,_,_,hF⟩ := A.smooth
  let g := fun t : ℝ => f (F.curve x (-t))
  have cg : Continuous g := hf.comp (C.comp (continuous_neg.prodMk continuous_const))
  have gz : g 0 = f x := by simp [g,(hF x).2.1]
  have low : Icc 0 b ⊆ {t | g t ≤ f p + ε} := by
    apply ((isClosed_le cg continuous_const).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
    · exact gz.le.trans hx
    rintro t ⟨ht,htb⟩
    have hd := decreasing (A.speed x (-t) (subset_closure ⟨ht,avoid t htb⟩)) zero_lt_one
    rw [neg_neg] at hd
    exact hd.mono fun _ h => h.le.trans ht
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa [g] using gz
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (-1) s := by
    intro s hs
    have hs' : s ∈ Ico 0 b := ⟨hs.1.le,hs.2.trans_le ht.2⟩
    have hh := A.speed x (-s) (subset_closure ⟨low (Ico_subset_Icc_self hs'),avoid s hs'⟩)
    simpa [Function.comp_def,g] using hh.scomp s (hasDerivAt_id' s).neg
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => -1) h cg.continuousOn hd
  rw [eq_div_iff (by linarith : t - 0 ≠ 0)] at he
  change g t = _
  linarith

private lemma enter (hf : Continuous f) (he : 0 < ε) (B : Block L ε) (D : ShellData L ε)
    (A : Adapted L ε F) (C : Continuous (flow F)) (x : M) (t : ℝ)
    (hy : F.curve x (-t) ∈ unionSet L ε) :
    ∀ᶠ s in 𝓝[>] t, F.curve x (-s) ∈ interior (unionSet L ε) := by
  have ct : Continuous (fun s : ℝ => F.curve x (-s)) :=
    C.comp (continuous_neg.prodMk continuous_const)
  by_cases hk : F.curve x (-t) ∈ shell L ε
  · rcases D.lower ⟨hk,hy⟩ with h|h
    · have hd := decreasing (A.speed x (-t) hk) zero_lt_one
      rw [neg_neg] at hd
      filter_upwards [hd] with s hs
      exact mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds
          (show f (F.curve x (-s)) < f p - ε from lt_of_lt_of_eq hs h)))
          (fun z hz => Or.inl ((show f z < f p - ε from hz).le)))
    obtain ⟨v,hv,hd⟩ := A.transverse x (-t) h
    have hm : F.curve x (-t) ∈ L.e.source ∧ height₂ L ε (F.curve x (-t)) = 0 := by
      obtain ⟨w,hw,hw'⟩ := h
      rw [← hw']
      exact ⟨member he B.fits w,sub_eq_zero.mpr ((free_iff he B.fits w).mpr hw)⟩
    have dec := decreasing hd hv
    rw [neg_neg] at dec
    filter_upwards [dec, eventually_nhdsWithin_of_eventually_nhds
      (ct.continuousAt.preimage_mem_nhds (L.e.open_source.mem_nhds hm.1))] with s hs hs'
    have hs0 : ‖(L.e (F.curve x (-s))).2‖^2 < ε/4 := sub_neg.mp (lt_of_lt_of_eq hs hm.2)
    apply mem_interior_iff_mem_nhds.mpr
    have co := ((continuous_snd.norm.pow 2).continuousAt.comp (L.e.continuousAt hs'))
    filter_upwards [L.e.open_source.mem_nhds hs', co.preimage_mem_nhds (gt_mem_nhds hs0)] with z hz hz'
    exact (union_iff he B hz).mpr (.inr (le_of_lt hz'))
  have hl : f (F.curve x (-t)) < f p + ε := by
    rcases hy with h|⟨z,hz⟩
    · change f _ ≤ f p - ε at h
      linarith
    · rw [← hz]
      linarith [(B.bounds z).2]
  have hi : F.curve x (-t) ∈ interior (unionSet L ε) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hk,
      hf.continuousAt.preimage_mem_nhds (gt_mem_nhds hl)] with y hy' h
    by_contra hh
    exact hy' (subset_closure ⟨(show f y < f p + ε from h).le,hh⟩)
  exact eventually_nhdsWithin_of_eventually_nhds
    (ct.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi))

theorem retract (hf : Continuous f) (he : 0 < ε) (B : Block L ε) (D : ShellData L ε)
    (A : Adapted L ε F) : ∃ τ, Retraction L ε F τ := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨T,X,hX,hF⟩ := A.smooth
  have C : Continuous (flow F) := continuous_iff_continuousAt.mpr fun z =>
    ((BoundaryTangentFlow.domain_open_smooth S T X hX F hF).2 z (A.complete _ _)).1
  let Y := unionSet L ε
  let U := sublevel f (f p + ε)
  have cl : IsClosed Y := (isClosed_le hf continuous_const).union B.compact.isClosed
  let G := fun z : ℝ × M => F.curve z.2 (-z.1)
  have cg : Continuous G := C.comp (continuous_fst.neg.prodMk continuous_snd)
  let J := fun x => Ici (0 : ℝ) ∩ {t | G (t,x) ∈ Y}
  let τ := fun x => sInf (J x)
  have bd (x) : BddBelow (J x) := ⟨0,fun _ h => h.1⟩
  have hit (x) (hx : x ∈ U) : τ x ∈ J x := by
    have cj : IsClosed (J x) := isClosed_Ici.inter
      (cl.preimage (cg.comp (continuous_id.prodMk continuous_const)))
    apply cj.csInf_mem _ (bd x)
    by_contra hn
    let t := max 0 (f x - (f p - ε))
    have ht : 0 ≤ t := le_max_left _ _
    have eq := decay hf A C hx (b := t) (fun s hs h => hn ⟨s,hs.1,h⟩) t ⟨ht,le_rfl⟩
    exact hn ⟨t,ht,Or.inl (show f (F.curve x (-t)) ≤ f p - ε by
      linarith [show f x - (f p - ε) ≤ t from le_max_right _ _])⟩
  have sub : Y ⊆ U := by
    rintro x (h|⟨z,rfl⟩)
    · exact le_trans h (by linarith : f p - ε ≤ f p + ε)
    · exact (B.bounds z).2.trans (by linarith)
  have zero (x) (hx : x ∈ Y) : τ x = 0 := by
    apply le_antisymm _ (hit x (sub hx)).1
    exact csInf_le (bd x) ⟨by exact le_refl (0 : ℝ),by change G (0,x) ∈ Y; simpa [G,(hF x).2.1]⟩
  have first (x) (s) (hs : s ∈ Ico 0 (τ x)) : G (s,x) ∉ Y :=
    fun h => hs.2.not_ge (csInf_le (bd x) ⟨hs.1,h⟩)
  have drop (x) (hx : x ∈ U) := decay hf A C hx (first x)
  have cont : ContinuousOn τ U := by
    intro x hx
    apply tendsto_order.mpr
    constructor
    · intro b hb
      by_cases h : b < 0
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact h.trans_le (hit y hy).1
      obtain ⟨V,W,_,hw,hv,hxw,hh⟩ := generalized_tube_lemma (isCompact_Icc (a := 0) (b := b))
        (isCompact_singleton (x := x)) (cl.isOpen_compl.preimage cg)
        (by rintro ⟨t,y⟩ ⟨ht,hy⟩; change y = x at hy; subst y; exact first x t ⟨ht.1,ht.2.trans_lt hb⟩)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hw.mem_nhds (hxw (mem_singleton x)))] with y hy hyw
      by_contra! hle
      exact hh (show (τ y,y) ∈ V ×ˢ W from ⟨hv ⟨(hit y hy).1,hle⟩,hyw⟩) (hit y hy).2
    · intro b hb
      obtain ⟨s,hs,hsb,hst⟩ := ((enter hf he B D A C x (τ x) (hit x hx).2).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)).and
          self_mem_nhdsWithin)).exists
      have c : Continuous (fun y => G (s,y)) := cg.comp (continuous_const.prodMk continuous_id)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (c.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hs))] with y hy
      exact lt_of_le_of_lt (csInf_le (bd y) ⟨le_trans (hit x hx).1 (le_of_lt hst),
        show G (s,y) ∈ Y from interior_subset hy⟩) hsb
  refine ⟨τ,cont,fun x hx => (hit x hx).1,zero,fun x hx => (hit x hx).2,
    fun x _ => first x,drop,sub,fun z => G (z.2.val * τ z.1,z.1),?_,?_,?_⟩
  · exact cg.comp_continuousOn (((continuous_subtype_val.comp continuous_snd).continuousOn.mul
      (cont.comp continuous_fst.continuousOn (fun _ hz => hz.1))).prodMk continuous_fst.continuousOn)
  · intro x hx
    refine ⟨fun r => ⟨rfl,?_⟩,by simp [G,(hF x).2.1],by simpa [G] using (hit x hx).2⟩
    have hn : 0 ≤ τ x := (hit x hx).1
    have hp := mul_nonneg r.property.1 hn
    change f (F.curve x (-(r.val * τ x))) ≤ _
    rw [drop x hx _ ⟨hp,mul_le_of_le_one_left hn r.property.2⟩]
    exact (sub_le_self _ hp).trans hx
  · intro x hx r
    simp [G,zero x hx,(hF x).2.1]

open private germ_unique smoothAt nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHessian
open Hessian
open Collars
private structure Direction (L : LocalModel S f p k q) (ε : ℝ) where
  c : ModelChart n a M
  hc : c ∈ S.smoothStructure.val
  v : Euclidean n
  g : Euclidean n → ℝ
  W : Set M
  op : IsOpen W
  valid : ∀ y ∈ W, IsChartExtension S f y c g ∧ 0 < fderiv ℝ g (c y).val v ∧
    (y ∈ free L ε → ∃ h, IsChartExtension S (height₂ L ε) y c h ∧
      0 < fderiv ℝ h (c y).val v)

private lemma positive_near {x : M} {c : ModelChart n a M} {g : Euclidean n → ℝ}
    {v : Euclidean n} (h : IsChartExtension S f x c g) (hp : 0 < fderiv ℝ g (c x).val v) :
    ∀ᶠ y in 𝓝 x, IsChartExtension S f y c g ∧ 0 < fderiv ℝ g (c y).val v := by
  have hs : ContDiffAt ℝ ∞ (fderiv ℝ g) (c x).val := (smoothAt h).fderiv_right (by simp)
  have ht : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt h.2.1)
  have hd : ContinuousAt (fun y => fderiv ℝ g (c y).val v) x :=
    (hs.continuousAt.comp (f := fun y => (c y).val) ht).clm_apply continuousAt_const
  exact (nearby h).and (hd.preimage_mem_nhds (lt_mem_nhds hp))

private lemma freeDirection (he : 0 < ε) (B : Block L ε) {x : M} (hx : x ∈ free L ε) :
    ∃ (c : ModelChart n a M) (g h : Euclidean n → ℝ) (v : Euclidean n),
      IsChartExtension S f x c g ∧ 0 < fderiv ℝ g (c x).val v ∧
      IsChartExtension S (height₂ L ε) x c h ∧ 0 < fderiv ℝ h (c x).val v := by
  obtain ⟨z,hz,rfl⟩ := hx
  let x := attach L ε z
  have hx := member he B.fits z
  have hn : (L.e x).2 ≠ 0 := by
    have hh := (free_iff he B.fits z).mpr hz
    change ‖(L.e x).2‖^2 = _ at hh
    intro h
    rw [h,norm_zero] at hh
    linarith
  obtain ⟨c,hc,sub,U,G,H,ho,sg,sh,eq,inv⟩ := L.smooth
  have hw := L.e.map_source hx
  have hg : ContDiffAt ℝ ∞ G (c x).val := sg.contDiffAt (ho.mem_nhds (eq x hx).1)
  have hh : ContDiffAt ℝ ∞ H (L.e x) := sh.contDiffAt (L.e.open_target.mem_nhds hw)
  have hx' : H (L.e x) = (c x).val := by rw [inv _ hw,L.e.left_inv hx]
  have iden : G ∘ H =ᶠ[𝓝 (L.e x)] id := by
    filter_upwards [L.e.open_target.mem_nhds hw] with y hy
    rw [Function.comp_apply,inv _ hy,(eq _ (L.e.map_target hy)).2,L.e.right_inv hy]; rfl
  let v := fderiv ℝ H (L.e x) (radial (L.e x))
  have hv : fderiv ℝ G (c x).val v = radial (L.e x) := by
    have hG : DifferentiableAt ℝ G (H (L.e x)) := hx'.symm ▸ hg.differentiableAt (by simp)
    have r := fderiv_comp (L.e x) hG (hh.differentiableAt (by simp))
    rw [iden.fderiv_eq,hx',fderiv_id] at r
    exact (congrArg (fun D : Space k q →L[ℝ] Space k q => D (radial (L.e x))) r).symm
  have aux (P : Space k q → ℝ) (hs : ContDiff ℝ ∞ P) (u : M → ℝ)
      (hu : ∀ y ∈ L.e.source, u y = P (L.e y))
      (hd : 0 < fderiv ℝ P (L.e x) (radial (L.e x))) :
      IsChartExtension S u x c (P ∘ G) ∧ 0 < fderiv ℝ (P ∘ G) (c x).val v := by
    refine ⟨⟨hc,sub hx,U,ho,(eq x hx).1,hs.comp_contDiffOn sg,?_⟩,?_⟩
    · filter_upwards [L.e.open_source.mem_nhds hx] with y hy
      rw [Function.comp_apply,(eq y hy).2,hu y hy]
    rw [fderiv_comp _ (hs.differentiable (by simp) _) (hg.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,hv,(eq x hx).2]
    exact hd
  obtain ⟨h1,h2⟩ := radial_deriv _ hn (f p) ε
  obtain ⟨h3,h4⟩ := aux _ ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add
    (contDiff_snd.norm_sq ℝ)) f L.form (by rw [h1]; norm_num)
  exact ⟨c,_,_,v,h3,h4,aux _ ((contDiff_snd.norm_sq ℝ).sub contDiff_const)
    (height₂ L ε) (fun _ _ => rfl) h2⟩

private lemma direction (hf : IsSmoothReal S f) (he : 0 < ε) (B : Block L ε)
    (D : ShellData L ε) (x : shell L ε) : ∃ d : Direction L ε, x.val ∈ d.W := by
  by_cases h : x.val ∈ free L ε
  · obtain ⟨c,g,t,v,hg,pg,ht,pt⟩ := freeDirection he B h
    obtain ⟨W,sub,ho,hx⟩ := mem_nhds_iff.mp ((positive_near hg pg).and (positive_near ht pt))
    exact ⟨⟨c,hg.1,v,g,W,ho,fun _ hy => ⟨(sub hy).1.1,(sub hy).1.2,
      fun _ => ⟨t,(sub hy).2⟩⟩⟩,hx⟩
  obtain ⟨c,g,v,W,_,hx,hv⟩ := regularPatch hf x.val (D.regular _ x.property).2.2
  obtain ⟨hg,hn⟩ := hv _ hx
  let w := (fderiv ℝ g (c x.val).val v)⁻¹ • v
  have hw : 0 < fderiv ℝ g (c x.val).val w := by simp [w,hn]
  obtain ⟨U,sub,ho,hu⟩ := mem_nhds_iff.mp (positive_near hg hw)
  exact ⟨⟨c,hg.1,w,g,U \ free L ε,ho.sdiff (free_closed L B),fun _ hy =>
    ⟨(sub hy.1).1,(sub hy.1).2,fun hh => (hy.2 hh).elim⟩⟩,hu,h⟩

private def coeff (d : Direction L ε) (r : M → ℝ) (x : M) :=
  r x * (fderiv ℝ d.g (d.c x).val d.v)⁻¹

private lemma coeffSmooth (d : Direction L ε) (r : M → ℝ) (hr : IsSmoothReal S r)
    (hw : tsupport r ⊆ d.W) : IsSmoothReal S (coeff d r) ∧ tsupport (coeff d r) ⊆ d.c.source := by
  have sub : tsupport (coeff d r) ⊆ tsupport r :=
    closure_mono (fun x hx h => hx (by simp [coeff,show r x = 0 from h]))
  refine ⟨?_,fun x hx => (d.valid x (hw (sub hx))).1.2.1⟩
  intro x
  by_cases h : x ∈ tsupport r
  · obtain ⟨⟨_,hc,U,ho,hx,hs,_⟩,hp,_⟩ := d.valid x (hw h)
    apply ScalarContDiffAt.mul (hr x)
    refine ScalarContDiffAt.inv (f := fun y => fderiv ℝ d.g (d.c y).val d.v) ?_ hp.ne'
    apply scalarContDiffAt_of_chart S.smoothStructure.property.1 d.hc hc
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ d.g) U :=
      hs.fderiv_of_isOpen ho (by simp)
    exact ⟨U,ho,hx,fun y => fderiv ℝ d.g y d.v,hd.clm_apply contDiffOn_const,
      Eventually.of_forall fun _ => rfl⟩
  apply ScalarContDiffAt.congr (ScalarContDiffAt.const _ _ 0 x)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  have hy0 : r y = 0 := by by_contra hh; exact hy (subset_closure hh)
  simp [coeff,hy0]

variable (T : TangentBundleStructure S)
private def piece (d : Direction L ε) (r : M → ℝ) : Section S :=
  weightedChartSection T d.c d.hc (coeff d r) d.v

private lemma pieceZero (d : Direction L ε) (r : M → ℝ) (x : M) (h : r x = 0) :
    piece T d r x = 0 := by
  simp [piece,weightedChartSection,coeff,h]

private lemma pieceEval (d : Direction L ε) (r : M → ℝ) {x : M}
    {c : ModelChart n a M} {u : M → ℝ} {g h : Euclidean n → ℝ}
    (hg : IsChartExtension S u x d.c g) (hh : IsChartExtension S u x c h) :
    fderiv ℝ h (c x).val (T.fiberCoordinates.equiv c hh.1 x hh.2.1 (piece T d r x)) =
      coeff d r x * fderiv ℝ g (d.c x).val d.v := by
  obtain ⟨U,ho,hx,G,hG,eq⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 d.c d.hc c hh.1) hg.2.1 hh.2.1
  have base : G (d.c x).val = (c x).val := eq.eq_of_nhds
  have ds := ((hG.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dh := ((smoothAt hh).differentiableAt (by simp)).hasFDerivAt
  have dg := ((smoothAt hg).differentiableAt (by simp)).hasFDerivAt
  have dc : HasFDerivAt (h ∘ G) ((fderiv ℝ h (c x).val).comp (fderiv ℝ G (d.c x).val))
      (d.c x).val := (show HasFDerivAt h (fderiv ℝ h (c x).val) (G (d.c x).val) by
        rw [base]; exact dh).comp _ ds
  have deriv := germ_unique hg.2.1 dg dc (by
    obtain ⟨_,_,_,_,_,_,eg⟩ := hg
    obtain ⟨_,_,_,_,_,_,eh⟩ := hh
    filter_upwards [eg,eh,eq] with y e1 e2 e3
    change G (d.c y).val = (c y).val at e3
    rw [Function.comp_apply,e3,e1,e2])
  have tr := TangentBundle.transition_jacobian S T.fiberCoordinates d.c c d.hc hh.1
    x hg.2.1 hh.2.1 U G ho hx hG eq (piece T d r x)
  rw [tr,deriv]
  simp [piece,weightedChartSection,hg.2.1]


private lemma along {X : SmoothField T} (hF : IsMaximalFamily X F)
    (x : M) (t : ℝ) (ht : t ∈ (F.interval x).carrier)
    {u : M → ℝ} {c : ModelChart n a M} {g : Euclidean n → ℝ}
    (hg : IsChartExtension S u (F.curve x t) c g) :
    HasDerivAt (u ∘ F.curve x) (fderiv ℝ g (c (F.curve x t)).val
      (T.fiberCoordinates.equiv c hg.1 _ hg.2.1 (X.val (F.curve x t)))) t := by
  have hi := (hF x).2.2.1
  have hc := hi.1.continuousAt ((F.interval x).isOpen.mem_nhds ht)
  have hd := (hi.2 t ht c hg.1 hg.2.1).2
  apply (((smoothAt hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
  obtain ⟨_,_,_,_,_,_,eq⟩ := hg
  exact eq.symm.comp_tendsto hc

private lemma completeFlow (X : SmoothField T) (hX : IsTangentToBoundary X)
    (hF : IsMaximalFamily X F) (K : Set M) (hk : IsCompact K)
    (hz : ∀ y ∉ K, X.val y = 0) : ∀ x t, t ∈ (F.interval x).carrier := by
  have hd := (BoundaryTangentFlow.domain_open_smooth S T X hX F hF).1
  obtain ⟨U,V,ho,_,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hk hd
    (by rintro ⟨t,y⟩ ⟨ht,_⟩; change t = 0 at ht; subst t; exact (hF y).1)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu (mem_singleton _)))
  have short (y : M) (s : ℝ) (hs : |s| < δ) : s ∈ (F.interval y).carrier := by
    by_cases h : y ∈ K
    · exact sub (show (s,y) ∈ U ×ˢ V from ⟨hball (by simpa [Metric.mem_ball,Real.dist_eq]),hv h⟩)
    have hi : IsIntegralCurveOn X univ (fun _ => y) := by
      refine ⟨continuousOn_const,fun t _ c hc hy => ⟨contDiffAt_const,?_⟩⟩
      simp only [hz y h,map_zero]
      exact hasDerivAt_const _ _
    exact ((hF y).2.2.2 D13Unified.OpenTimeInterval.whole (fun _ => y)
      (mem_univ _) rfl hi).1 (mem_univ s)
  intro x t
  obtain ⟨m,hm⟩ := exists_nat_gt (|t| / δ)
  have hm0 : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  let r := t / m
  have hr : |r| < δ := by
    rw [show r = t / m from rfl,abs_div,abs_of_pos hm0,div_lt_iff₀ hm0]
    linarith [(div_lt_iff₀ hδ).mp hm]
  have step (i : ℕ) : (i : ℝ) * r ∈ (F.interval x).carrier := by
    induction i with
    | zero => simpa using (hF x).1
    | succ i ih =>
      have h := short (F.curve x (i * r)) r hr
      rw [(BoundaryTangentFlow.lifespan_flow_law S T X hX F hF x _ ih).1] at h
      simpa only [Nat.cast_succ,add_mul,one_mul,mem_ofPred_eq] using h
  have e : (m : ℝ) * r = t := by unfold r; field_simp
  exact e ▸ step m

private lemma tangentZero {m : ℕ} {b : ModelKind} : FaceTangent m b 0 := by
  cases m <;> cases b <;> simp [FaceTangent]

set_option maxHeartbeats 2000000 in
theorem existsAdapted (hf : IsSmoothReal S f) (he : 0 < ε) (B : Block L ε)
    (D : ShellData L ε) : ∃ F, Adapted L ε F := by
  classical
  let := S.topologicalManifold.hausdorff
  obtain ⟨T⟩ := TangentBundle.exists_bundle S
  obtain ⟨χ,_,_,⟨V,ho,hsub,hχ⟩,hb,hk⟩ := Partition.compactSmoothCutoff S (shell L ε)
    (boundary S)ᶜ D.compact (isClosed_intrinsicBoundary S).isOpen_compl
    (fun x hx => (D.regular x hx).2.1)
  have hv : V ⊆ tsupport χ := fun x hx =>
    subset_closure (show χ x ≠ 0 by rw [hχ hx]; exact one_ne_zero)
  let I := ↥(shell L ε)
  choose d hd using direction hf he B D
  let U : Option I → Set M
    | none => (shell L ε)ᶜ
    | some i => (d i).W ∩ V
  have ou : ∀ i, IsOpen (U i) := by
    rintro (_|i)
    · exact isClosed_closure.isOpen_compl
    · exact (d i).op.inter ho
  have cover (x) : ∃ i, x ∈ U i := by
    by_cases h : x ∈ shell L ε
    · exact ⟨some ⟨x,h⟩,hd ⟨x,h⟩,hsub h⟩
    exact ⟨none,h⟩
  obtain ⟨ρ,hs,hn,hl,sum,supp⟩ := Partition.smoothPartition S U ou cover
  let r := fun i : I => ρ (some i)
  have hw (i : I) : tsupport (r i) ⊆ (d i).W := fun _ hx => (supp (some i) hx).1
  have lf : LocallyFinite (fun i => tsupport (r i)) := hl.comp_injective (Option.some_injective _)
  have total (y) (hy : y ∈ shell L ε) : ∑ᶠ i, r i y = 1 := by
    have h0 : ρ none y = 0 := by
      by_contra h
      exact supp none (subset_closure h) hy
    have h := sum y
    rw [split_sum ρ hl y,h0,zero_add] at h
    exact h
  let P := fun i : I => piece T (d i) (r i)
  have sm (i : I) : letI := T.topology
      MapData.IsSmoothMap S T.manifold (fun y => ⟨y,P i y⟩) := by
    obtain ⟨hs',hc⟩ := coeffSmooth (d i) (r i) (hs _) (hw i)
    exact weightedChartSection_smooth T (d i).c (d i).hc _ hs' hc _
  have zero (i : I) (y) (hy : y ∉ tsupport (r i)) : P i y = 0 :=
    pieceZero T _ _ y (not_not.mp fun h => hy (subset_closure h))
  let X : SmoothField T := ⟨fun y => ∑ᶠ i, P i y,section_finsum_smooth T P _ lf zero sm⟩
  have vanish (y) (hy : y ∉ tsupport χ) : X.val y = 0 := by
    have hz (i : I) : P i y = 0 := zero i y (fun h => hy (hv (supp (some i) h).2))
    change ∑ᶠ i, P i y = 0
    simp only [hz,finsum_zero]
  have tangent : IsTangentToBoundary X := by
    intro y hy c hc hcy
    rw [vanish y (fun h => hb h hy),map_zero]
    exact tangentZero
  obtain ⟨F,hF⟩ := BoundaryTangentFlow.maximal_family_exists S T X tangent
  have allT := completeFlow T X tangent hF _ hk vanish
  have finite (y) : (Function.support (fun i => r i y)).Finite :=
    (lf.point_finite y).subset fun _ hi => subset_closure hi
  let s := fun y => (finite y).toFinset
  have active (y) (i) (hi : i ∈ s y) : 0 < r i y :=
    lt_of_le_of_ne (hn (some i) y).1 (Ne.symm ((finite y).mem_toFinset.mp hi))
  have ok (y) (i) (hi : i ∈ s y) := (d i).valid y (hw i (subset_closure (active y i hi).ne'))
  have norm (y) (hy : y ∈ shell L ε) : ∑ i ∈ s y, r i y = 1 := by
    rw [← total y hy]
    exact (finsum_eq_sum_of_support_subset _ (fun i hi => (finite y).mem_toFinset.mpr hi)).symm
  have xs (y) : X.val y = ∑ i ∈ s y, P i y := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact (finite y).mem_toFinset.mpr (fun h => hi (pieceZero T _ _ y h))
  refine ⟨F,⟨T,X,tangent,hF⟩,allT,?_,?_⟩
  · intro x t hy
    let y := F.curve x t
    obtain ⟨c,g,hg⟩ := extension hf y
    have eq : fderiv ℝ g (c y).val (T.fiberCoordinates.equiv c hg.1 y hg.2.1 (X.val y)) = 1 := by
      rw [xs,map_sum,map_sum,← norm y hy]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hext,hp,_⟩ := ok y i hi
      rw [pieceEval T (d i) (r i) hext hg]
      unfold coeff
      rw [mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
    exact eq ▸ along T hF x t (allT x t) hg
  · intro x t hy
    let y := F.curve x t
    have ne : (s y).Nonempty := by
      by_contra h
      have h1 := norm y (D.outgoing hy)
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at h1
    obtain ⟨j,hj⟩ := ne
    obtain ⟨g,hg,_⟩ := (ok y j hj).2.2 hy
    refine ⟨_,?_,along T hF x t (allT x t) hg⟩
    rw [xs,map_sum,map_sum]
    apply Finset.sum_pos _ ⟨j,hj⟩
    intro i hi
    obtain ⟨_,hp,h⟩ := ok y i hi
    obtain ⟨u,hu,pu⟩ := h hy
    rw [pieceEval T (d i) (r i) hu hg]
    exact mul_pos (mul_pos (active y i hi) (inv_pos.mpr hp)) pu

theorem deform : result.{u} := by
  intro n k q a M inst S f p L ε hf he B D
  exact ⟨existsAdapted hf he B D,fun _ A => retract (scalarCont hf) he B D A⟩

end JointTopology.SharpShell
