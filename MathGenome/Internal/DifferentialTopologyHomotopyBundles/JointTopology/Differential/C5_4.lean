import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DWhitneyChart
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointTopology.WhitneyMove
open DWhitneyChart.Model SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u v
variable {m : ℕ} {j k : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] {g : ℝ → ℝ} {a b : ℝ}

private lemma timeSub (p : IsProfile g a b) : Icc a b ⊆ times := by
  obtain ⟨ha,_,hb,_⟩ := p
  rintro t ⟨l,r⟩
  exact ⟨by linarith, by linarith⟩

private lemma det_calc (m : ℕ) {t : ℝ} (d : DifferentiableAt ℝ g t) :
    frameDet m g t = deriv g t := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let D := (X+Y).prod (deriv g t • Y)
  have hd : HasFDerivAt (fun p : Plane => alpha p.1 + beta g p.2) D (t,t) := by
    simpa [alpha, beta, Prod.mk_add_mk, Function.comp_def, X,Y,D] using
      (X.hasFDerivAt (x := (t,t)) |>.add Y.hasFDerivAt).prodMk
        (d.hasDerivAt.comp_hasFDerivAt (f := Y) (t,t) Y.hasFDerivAt)
  have h := hd.prodMap (((t,t),0) : ProductSpace m)
    (hasFDerivAt_id (𝕜 := ℝ) (0 : NormalBlock m × NormalBlock m))
  unfold frameDet
  rw [show fderiv ℝ (frameSum m g) ((t,t),0) = _ from h.fderiv]
  change LinearMap.det (D.toLinearMap.prodMap (LinearMap.id : Module.End ℝ (NormalBlock m × NormalBlock m))) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  let B := Module.Basis.singleton Unit ℝ
  let I : Matrix Unit Unit ℝ := 1
  rw [← LinearMap.det_toMatrix (B.prod B)]
  have H : LinearMap.toMatrix (B.prod B) (B.prod B) D.toLinearMap =
      Matrix.fromBlocks I I 0 (deriv g t • I) := by
    ext (i|i) (j|j) <;> simp [LinearMap.toMatrix_apply, Module.Basis.prod_apply,
      B,I,X,Y,D]
  rw [H, Matrix.det_fromBlocks_zero₂₁]
  simp [I]

theorem signs : signsType := by
  intro m g a b p
  have inc := timeSub p
  obtain ⟨_,hab,_,smooth,ha,hb,na,nb,neg,pos⟩ := p
  have diff (x) (hx : x ∈ Icc a b) :=
    (smooth.contDiffAt (isOpen_Ioo.mem_nhds (inc hx))).differentiableAt (by simp)
  have da := diff a (left_mem_Icc.mpr hab.le)
  have db := diff b (right_mem_Icc.mpr hab.le)
  have la : deriv g a ≤ 0 := by
    apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp da.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE a))
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    rw [slope_def_field, ha, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg x hx).le (sub_nonneg.mpr hx.1.le)
  have lb : 0 ≤ deriv g b := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp db.hasDerivAt).mono_left
      (nhdsLT_le_nhdsNE b))
    filter_upwards [Ioo_mem_nhdsLT hab] with x hx
    rw [slope_def_field, hb, sub_zero]
    exact div_nonneg_of_nonpos (neg x hx).le (sub_nonpos.mpr hx.2.le)
  rw [det_calc m da, det_calc m db]
  exact ⟨na,nb, by rw [Real.sign_of_neg (lt_of_le_of_ne la na),
    Real.sign_of_pos (lt_of_le_of_ne lb nb.symm)]⟩

private lemma nonpos (p : IsProfile g a b) {t : ℝ} (ht : t ∈ Icc a b) : g t ≤ 0 := by
  obtain ⟨_,_,_,_,ha,hb,_,_,neg,_⟩ := p
  rcases ht.1.eq_or_lt with e|l
  · rw [← e,ha]
  rcases ht.2.eq_or_lt with e|r
  · rw [e,hb]
  exact (neg t ⟨l,r⟩).le

private lemma cutoff {O : Set ℝ} (hab : a < b) (ho : IsOpen O) (sub : Icc a b ⊆ O) :
    ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      (∀ x, ζ x ∈ Icc 0 1) ∧ ∀ x ∈ Icc a b, ζ x = 1 := by
  obtain ⟨δ,hd,hδ⟩ := isCompact_Icc.exists_thickening_subset_open ho sub
  let z : ContDiffBump ((a+b)/2) :=
    ⟨(b-a)/2,(b-a)/2+δ/2,by linarith,by linarith⟩
  refine ⟨z,z.contDiff,z.hasCompactSupport,?_,fun _ => ⟨z.nonneg,z.le_one⟩,?_⟩
  · rw [z.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    change _ ≤ _ ∧ _ ≤ (b-a)/2+δ/2 at hx
    apply hδ
    rw [Metric.mem_thickening_iff]
    by_cases l : x < a
    · refine ⟨a,left_mem_Icc.mpr hab.le,?_⟩
      rw [Real.dist_eq,abs_lt]
      dsimp [z] at hx
      constructor <;> linarith
    by_cases r : b < x
    · refine ⟨b,right_mem_Icc.mpr hab.le,?_⟩
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    exact ⟨x,⟨le_of_not_gt l,le_of_not_gt r⟩,by simpa⟩
  · rintro x ⟨l,r⟩
    apply z.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    dsimp [z]
    constructor <;> linarith

private lemma liftData (p : IsProfile g a b) (O : Set (ProductSpace m))
    (ho : IsOpen O) (sub : region g a b ×ˢ {(0,0)} ⊆ O) :
    ∃ (h : ℝ → ℝ) (ρ : NormalBlock m → ℝ),
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ times ∧
      (∀ t, 0 ≤ h t) ∧ (∀ t ∈ times, 0 < g t + h t) ∧
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Metric.ball 0 1 ∧ (∀ v, ρ v ∈ Icc 0 1) ∧ ρ 0 = 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ tsupport h, ∀ v ∈ tsupport ρ,
        ((t,g t + s*h t*ρ v),0,v) ∈ O := by
  let Z := ℝ × ℝ × ℝ × NormalBlock m
  let A : Set Z := {x | x.2.1 ∈ times}
  let H : Z → ProductSpace m := fun (r,t,c,v) => ((t,g t + r*(c-g t)),0,v)
  have op : IsOpen A := isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  have gc := p.2.2.2.1.continuousOn
  have hc : ContinuousOn H A := by
    have gg : ContinuousOn (fun x : Z => g x.2.1) A :=
      gc.comp (continuous_fst.comp continuous_snd).continuousOn (fun _ h => h)
    unfold H
    exact ((continuous_fst.comp continuous_snd).continuousOn |>.prodMk
      (gg.add (continuous_fst.continuousOn.mul
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn.sub gg)))).prodMk
          (continuousOn_const.prodMk (continuous_snd.comp
            (continuous_snd.comp continuous_snd)).continuousOn)
  have base : Icc 0 1 ×ˢ (Icc a b ×ˢ {(0,(0 : NormalBlock m))}) ⊆ A ∩ H ⁻¹' O := by
    rintro ⟨r,t,w⟩ ⟨hr,ht,hw⟩
    change w = (0,0) at hw
    subst w
    refine ⟨timeSub p ht,sub ⟨⟨ht,?_⟩,rfl⟩⟩
    change g t + r*(0-g t) ∈ Icc (g t) 0
    have hn := nonpos p ht
    constructor <;> nlinarith [hr.1,hr.2]
  obtain ⟨J,B,_,bo,hJ,hB,hJB⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_Icc.prod isCompact_singleton) (hc.isOpen_inter_preimage op ho) base
  obtain ⟨I,V,io,vo,hI,hV,hIV⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton bo hB
  obtain ⟨C,hC,D,hD,cd⟩ := mem_nhds_prod_iff.mp (vo.mem_nhds (hV (mem_singleton _)))
  obtain ⟨c,hcC,cp⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hC) (self_mem_nhdsWithin (s := Ioi 0)))
  change 0 < c at cp
  obtain ⟨ρ,rs,rc,rd,rr,r0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem hD (Metric.ball_mem_nhds _ zero_lt_one))
  obtain ⟨ζ,zd,zc,zs,zr,zone⟩ := cutoff p.2.1
    (io.inter (gc.isOpen_inter_preimage (show IsOpen times from isOpen_Ioo)
      (isOpen_Iio (a := c)))) (fun t ht => ⟨hI ht,timeSub p ht,(nonpos p ht).trans_lt cp⟩)
  let h := fun t => ζ t * (c-g t)
  have incl : tsupport h ⊆ tsupport ζ := by
    apply closure_mono
    intro x hx e
    exact hx (by simp [h,show ζ x = 0 from e])
  have nn (t) : 0 ≤ h t := by
    by_cases l : t ∈ tsupport ζ
    · exact mul_nonneg (zr t).1 (sub_nonneg.mpr (le_of_lt (zs l).2.2))
    simp [h,show ζ t = 0 from (notMem_tsupport_iff_eventuallyEq.mp l).eq_of_nhds]
  refine ⟨h,ρ,?_,IsCompact.of_isClosed_subset zc (isClosed_tsupport _) incl,
    fun _ ht => (zs (incl ht)).2.1,nn,?_,rd,rc,fun _ hv => (rs hv).2,
    fun v => rr (mem_range_self v),r0,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases l : t ∈ tsupport ζ
    · exact zd.contDiffAt.mul (contDiffAt_const.sub
        (p.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds (zs l).2.1)))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (mt (@incl t) l))
  · intro t ht
    by_cases htab : t ∈ Icc a b
    · simp [h,zone t htab,cp]
    apply add_pos_of_pos_of_nonneg _ (nn t)
    apply p.2.2.2.2.2.2.2.2.2 t ht
    by_cases h : a ≤ t
    · exact .inr (lt_of_not_ge fun r => htab ⟨h,r⟩)
    exact .inl (lt_of_not_ge h)
  · intro s hs t ht v hv
    have rv := rr (mem_range_self v)
    have r : s*ζ t*ρ v ∈ Icc 0 1 :=
      ⟨mul_nonneg (mul_nonneg hs.1 (zr t).1) rv.1,
        (mul_le_of_le_one_left rv.1 ((mul_le_of_le_one_left (zr t).1 hs.2).trans (zr t).2)).trans rv.2⟩
    have k := hJB (show (s*ζ t*ρ v,t,c,v) ∈ J ×ˢ B from
      ⟨hJ r,hIV ⟨(zs (incl ht)).1,cd ⟨hcC,(rs hv).1⟩⟩⟩)
    unfold h
    rw [show s*(ζ t*(c-g t))*ρ v = s*ζ t*ρ v*(c-g t) by ring]
    exact k.2

variable {T : Manifold (2*m) k N} {e : OpenPartialHomeomorph (ProductSpace m) N}

private lemma chartMap (chart : IsSmoothChart T e)
    {A : ProductSpace m → ProductSpace m} (ha : ContDiff ℝ ∞ A)
    {y : N} (hy : y ∈ e.target) (hz : A (e.symm y) ∈ e.source) :
    ManifoldContDiffAt ⊤ T.smoothStructure.val T.smoothStructure.val
      (fun x => e (A (e.symm x))) y := by
  have ac : ContinuousAt (A ∘ e.symm) y := ha.continuous.continuousAt.comp (e.symm.continuousAt hy)
  refine ⟨(e.continuousAt hz).comp (f := A ∘ e.symm) ac,?_⟩
  intro c hc d hd cy dz
  have inv := (chart c hc _ (e.map_target hy) (by rwa [e.right_inv hy])).2
  rw [e.right_inv hy] at inv
  obtain ⟨U,uo,uy,G,gd,ge⟩ := inv
  have eq : G (c y).val = e.symm y := (ge (c y) uy).trans (by simp only [c.left_inv cy])
  let V := e.source ∩ e ⁻¹' d.source
  have vo : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source d.open_source
  have vd : ContDiffOn ℝ ∞ (fun x => (d (e x)).val) V :=
    fun x hx => (chart d hd x hx.1 hx.2).1.contDiffWithinAt
  have ag := ha.comp_contDiffOn gd
  refine ⟨U ∩ (A ∘ G) ⁻¹' V, ag.continuousOn.isOpen_inter_preimage uo vo,
    ⟨uy,?_⟩,_,vd.comp (ag.mono inter_subset_left) (fun _ hx => hx.2),?_⟩
  · change A (G (c y).val) ∈ V
    rw [eq]
    exact ⟨hz,dz⟩
  · have cc : ContinuousAt (fun z => (c z).val) y :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt cy)
    filter_upwards [c.open_source.mem_nhds cy, cc.preimage_mem_nhds (uo.mem_nhds uy)] with z h h'
    simp only [Function.comp_apply,ge (c z) h',c.left_inv h]

variable {S : Manifold m j M} {f F : M → N}

private lemma localImm (hf : IsSmoothImmersion S T f)
    (loc : ∀ x, ∃ A B : N → N,
      ManifoldContDiffAt ⊤ T.smoothStructure.val T.smoothStructure.val A (f x) ∧
      ManifoldContDiffAt ⊤ T.smoothStructure.val T.smoothStructure.val B (F x) ∧
      A ∘ f =ᶠ[𝓝 x] F ∧ B ∘ F =ᶠ[𝓝 x] f) :
    IsSmoothImmersion S T F := by
  have cover := T.smoothStructure.property.1.1
  have smooth : IsSmooth S T F := by
    intro x
    obtain ⟨A,_,h,_,eq,_⟩ := loc x
    exact manifoldContDiffAt_congr (manifoldContDiffAt_comp cover (hf.1 x) h) eq
  refine ⟨smooth,?_⟩
  intro x
  obtain ⟨_,B,_,hb,_,eq⟩ := loc x
  obtain ⟨c,hc,cx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,dx⟩ := cover (F x)
  obtain ⟨j,hj,jx⟩ := cover (f x)
  apply SliceStructures.immersion_of_coordinate_retraction S T F smooth x c d hc hd cx dx
  have ret := SubmanifoldRestrictions.immersion_coordinate_recovery S T f hf.1 hf.2 x
    c j hc hj cx jx
  have jb : B (F x) ∈ j.source := by rw [show B (F x) = f x from eq.eq_of_nhds]; exact jx
  have h : LocalCoordinateExtension ⊤ (fun y => (d (F y)).val)
      (fun y => (j (B (F y))).val) x :=
    LocalCoordinateExtension.precomp (ι := fun z : N => (d z).val)
      (f := fun z => (j (B z)).val) (hb.2 d hd j hj dx jb) (smooth x).1 rfl
  exact LocalCoordinateExtension.comp ret (LocalCoordinateExtension.congr h
    (eq.fun_comp (fun z => (j z).val)))


private lemma closedPiece [T2Space M] {R : Set M} (emb : IsEmbedding (R.domRestrict f))
    {K : Set N} (kc : IsCompact K) (sub : K ⊆ f '' R) :
    IsClosed (R ∩ f ⁻¹' K) := by
  have eq : R.domRestrict f '' (R.domRestrict f ⁻¹' K) = K := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact ⟨⟨x,hx⟩,hz,rfl⟩
  have h := (emb.isCompact_iff.mpr (eq.symm ▸ kc)).image
    (continuous_subtype_val (p := fun x => x ∈ R))
  have eq' : Subtype.val '' (R.domRestrict f ⁻¹' K) = R ∩ f ⁻¹' K := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  rw [eq'] at h
  exact h.isClosed

variable {L R : Set M} {W : Set N}
private lemma rightOpen [T2Space M] (cf : Continuous f) (dis : Disjoint L R)
    (emb : IsEmbedding (L.domRestrict f)) (leq : f '' L = e '' leftSheet alpha)
    (ls : leftSheet alpha ⊆ e.source) (wo : IsOpen W) (iso : f ⁻¹' W ⊆ L ∪ R)
    {x : M} (xr : x ∈ R) (xw : f x ∈ W) (xt : f x ∈ e.target)
    (ht : (e.symm (f x)).1.1 ∈ times) : R ∈ 𝓝 x := by
  obtain ⟨l,r,_,h₁,h₂⟩ := exists_Icc_mem_subset_of_mem_nhds
    (show times ∈ 𝓝 (e.symm (f x)).1.1 from isOpen_Ioo.mem_nhds ht)
  let D : Set (ProductSpace m) := (alpha '' Icc l r) ×ˢ (disk m ×ˢ {0})
  have ds : D ⊆ leftSheet alpha :=
    Set.prod_mono (image_mono h₂) (Subset.refl _)
  have dc : IsCompact D :=
    (isCompact_Icc.image (show Continuous alpha from continuous_id.prodMk continuous_const)).prod
      ((isCompact_closedBall _ _).prod isCompact_singleton)
  have cl := closedPiece emb (dc.image_of_continuousOn (e.continuousOn.mono (ds.trans ls)))
    (by rw [leq]; exact image_mono ds)
  have nx : x ∉ L ∩ f ⁻¹' (e '' D) := fun h => Set.disjoint_left.mp dis h.1 xr
  have cont : ContinuousAt (fun y => (e.symm (f y)).1.1) x :=
    ((e.symm.continuousAt xt).comp cf.continuousAt).fst.fst
  filter_upwards [(wo.preimage cf).mem_nhds xw,cl.isOpen_compl.mem_nhds nx,
    cont.preimage_mem_nhds h₁] with y yw yn yt
  rcases iso yw with yl|yr
  · exfalso
    apply yn
    obtain ⟨z,hz,ez⟩ := (show f y ∈ e '' leftSheet alpha by rw [← leq]; exact mem_image_of_mem f yl)
    have eq := (congrArg e.symm ez.symm).trans (e.left_inv (ls hz))
    change (e.symm (f y)).1.1 ∈ Icc l r at yt
    rw [eq] at yt
    obtain ⟨t,_,et⟩ := hz.1
    exact ⟨yl,z,⟨⟨t,by rw [← et] at yt; exact yt,et⟩,hz.2⟩,ez⟩
  exact yr

private def shear (s : ℝ) (h : ℝ → ℝ) (ρ : NormalBlock m → ℝ)
    (z : ProductSpace m) : ProductSpace m :=
  ((z.1.1,z.1.2 + s*h z.1.1*ρ z.2.2),z.2)

private lemma shearSmooth (s : ℝ) {h : ℝ → ℝ} {ρ : NormalBlock m → ℝ}
    (hd : ContDiff ℝ ∞ h) (rd : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (shear s h ρ) := by
  unfold shear
  fun_prop

private lemma unchanged {s : ℝ} {h : ℝ → ℝ} {ρ : NormalBlock m → ℝ} {t : ℝ}
    {v : NormalBlock m} (off : ¬(t ∈ tsupport h ∧ v ∈ tsupport ρ)) :
    shear s h ρ (graph g t v) = graph g t v := by
  by_cases l : h t = 0
  · simp [shear,graph,beta,l]
  have r : ρ v = 0 := by
    by_contra n
    exact off ⟨subset_closure l,subset_closure n⟩
  simp [shear,graph,beta,r]

variable {h : ℝ → ℝ} {ρ : NormalBlock m → ℝ} {s : ℝ}

private lemma glue (hf : IsSmoothImmersion S T f) (chart : IsSmoothChart T e)
    (hd : ContDiff ℝ ∞ h) (rd : ContDiff ℝ ∞ ρ)
    (src : ∀ x ∈ R, f x ∈ e.target ∧ shear s h ρ (e.symm (f x)) ∈ e.source)
    (eq : ∀ x ∈ R, F x = e (shear s h ρ (e.symm (f x))))
    (dich : ∀ x, R ∈ 𝓝 x ∨ F =ᶠ[𝓝 x] f) : IsSmoothImmersion S T F := by
  apply localImm hf
  intro x
  rcases dich x with r|u
  · have inv (z : ProductSpace m) : shear (-s) h ρ (shear s h ρ z) = z := by
      simp [shear]
    have rx := mem_of_mem_nhds r
    obtain ⟨xt,xs⟩ := src x rx
    refine ⟨_,_,chartMap chart (shearSmooth s hd rd) xt xs,
      chartMap chart (shearSmooth (-s) hd rd) ?_ ?_,?_,?_⟩
    · rw [eq x rx]
      exact e.map_source xs
    · rw [eq x rx,e.left_inv xs,inv]
      exact e.map_target xt
    · filter_upwards [r] with y ry
      exact (eq y ry).symm
    · filter_upwards [r] with y ry
      simp only [Function.comp_apply,eq y ry,e.left_inv (src y ry).2,inv,
        e.right_inv (src y ry).1]
  · have idd := manifoldContDiff_id ⊤ _ T.smoothStructure.property.1
    exact ⟨id,id,idd _,idd _,u.symm,u⟩

omit [TopologicalSpace M] [TopologicalSpace N] in
private lemma pairCriterion {p q : N}
    (off : ∀ x ∉ R, F x = f x)
    (removed : ∀ x ∈ R, ∀ y, F x = F y → x = y ∨ F x = f x ∧ F y = f y)
    (old : ∀ x ∈ R, ∀ y, f x = f y → x = y ∨ f x = p ∨ f x = q ∨ F x = f x)
    (corner : ∀ x, f x = p ∨ f x = q → x ∈ L ∪ R)
    (sep : ∀ x ∈ R, ∀ y ∈ L, F x ≠ F y)
    (inj : InjOn f L) (inj' : InjOn f R) :
    ∀ x y, DoubleData.DoublePair F x y ↔ DoubleData.DoublePair f x y ∧ f x ≠ p ∧ f x ≠ q := by
  have same (x y) (ne : x ≠ y) (eq : F x = F y) : F x = f x := by
    by_cases r : x ∈ R
    · exact ((removed x r y eq).resolve_left ne).1
    exact off x r
  have sym (x y) (ne : x ≠ y) (eq : f x = f y) (np : f x ≠ p) (nq : f x ≠ q) :
      F x = f x := by
    by_cases r : x ∈ R
    · exact (((old x r y eq).resolve_left ne).resolve_left np).resolve_left nq
    exact off x r
  intro x y
  constructor
  · rintro ⟨ne,eq⟩
    have e := (same x y ne eq).symm.trans (eq.trans (same y x ne.symm eq.symm))
    have bad (c : f x = p ∨ f x = q) : False := by
      rcases corner x c with a|a <;> rcases corner y (e ▸ c) with b|b
      · exact ne (inj a b e)
      · exact sep y b x a eq.symm
      · exact sep x a y b eq
      · exact ne (inj' a b e)
    exact ⟨⟨ne,e⟩,fun z => bad (.inl z),fun z => bad (.inr z)⟩
  · rintro ⟨⟨ne,eq⟩,np,nq⟩
    exact ⟨ne,(sym x y ne eq np nq).trans (eq.trans
      (sym y x ne.symm eq.symm (eq ▸ np) (eq ▸ nq)).symm)⟩

set_option maxHeartbeats 500000 in
theorem move : moveType.{u,v} := by
  classical
  intro m j k M N _ _ S T f L R e U g a b marked no W wo wc
  let := S.topologicalManifold.hausdorff
  obtain ⟨_,hf,dis,el,er,p,fr,_⟩ := marked
  obtain ⟨_,_,chart,_,us,al,be,ds,leq,req⟩ := fr
  obtain ⟨V,vo,vc,iso⟩ := no
  have z : (0 : NormalBlock m) ∈ disk m := Metric.mem_closedBall_self zero_le_one
  have ls : leftSheet alpha ⊆ e.source := by
    rintro ⟨q,u,v⟩ ⟨hq,hu,hv⟩
    change v = 0 at hv
    subst v
    exact us ⟨al hq,hu,z⟩
  have gs (t) (ht : t ∈ times) (v : NormalBlock m) (hv : v ∈ disk m) :
      graph g t v ∈ e.source := us ⟨be ⟨t,ht,rfl⟩,z,hv⟩
  have gr (t) (ht : t ∈ times) (v : NormalBlock m) (hv : v ∈ disk m) :
      e (graph g t v) ∈ f '' R := by
    rw [req]
    exact ⟨graph g t v,⟨⟨t,ht,rfl⟩,rfl,hv⟩,rfl⟩
  have rep (x) (xr : x ∈ R) :
      ∃ t ∈ times, ∃ v ∈ disk m, f x = e (graph g t v) := by
    have hx : f x ∈ f '' R := mem_image_of_mem f xr
    rw [req] at hx
    obtain ⟨⟨q,u,v⟩,⟨⟨t,ht,et⟩,hu,hv⟩,ex⟩ := hx
    change beta g t = q at et
    change u = 0 at hu
    subst q u
    exact ⟨t,ht,v,hv,ex.symm⟩
  let O := e.source ∩ e ⁻¹' (W ∩ V)
  have oo : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source (wo.inter vo)
  have sub : region g a b ×ˢ {(0,0)} ⊆ O := by
    rintro ⟨q,w⟩ ⟨hq,hw⟩
    change w = (0,0) at hw
    subst w
    have hq' : e (q,0,0) ∈ e '' (region g a b ×ˢ {(0,0)}) :=
      ⟨(q,0,0),⟨hq,rfl⟩,rfl⟩
    exact ⟨us ⟨ds hq,z,z⟩,wc hq',vc hq'⟩
  obtain ⟨h,ρ,hd,hc,ht,hn,hp,rd,rc,rt,rr,r0,sweep⟩ := liftData p O oo sub
  have vd {v} (hv : v ∈ tsupport ρ) : v ∈ disk m := Metric.ball_subset_closedBall (rt hv)
  let F := fun (s : ℝ) x => if x ∈ R then e (shear s h ρ (e.symm (f x))) else f x
  have off (s) (x) (xr : x ∉ R) : F s x = f x := ite_eq_right xr
  have form (s) (x) (xr : x ∈ R) (t) (l : t ∈ times) (v) (r : v ∈ disk m)
      (eq : f x = e (graph g t v)) :
      F s x = e (shear s h ρ (graph g t v)) := by
    simp only [F,ite_eq_left xr,eq,e.left_inv (gs t l v r)]
  have inside (s) (hs : s ∈ Icc (0 : ℝ) 1) (t) (l : t ∈ times) (v) (r : v ∈ disk m) :
      shear s h ρ (graph g t v) ∈ e.source := by
    by_cases hr : t ∈ tsupport h ∧ v ∈ tsupport ρ
    · exact (sweep s hs t hr.1 v hr.2).1
    rw [unchanged hr]
    exact gs t l v r
  have ini : F 0 = f := by
    funext x
    by_cases xr : x ∈ R
    · obtain ⟨t,l,v,r,eq⟩ := rep x xr
      rw [form 0 x xr t l v r eq,eq]
      simp [shear]
    exact off _ _ xr
  have active (x) (neq : F 1 x ≠ f x) : x ∈ R ∧ F 1 x ∈ V ∧ f x ∈ V := by
    have xr : x ∈ R := Classical.byContradiction fun n => neq (off _ _ n)
    obtain ⟨t,l,v,r,eq⟩ := rep x xr
    have hr : t ∈ tsupport h ∧ v ∈ tsupport ρ := by
      by_contra n
      exact neq (by rw [form 1 x xr t l v r eq,unchanged n,eq])
    rw [form 1 x xr t l v r eq,eq]
    refine ⟨xr,(sweep 1 (by simp) t hr.1 v hr.2).2.2,?_⟩
    simpa [graph,beta] using (show e ((t,g t + 0*h t*ρ v),0,v) ∈ V from
      (sweep 0 (by simp) t hr.1 v hr.2).2.2)
  have injL : InjOn f L := fun x hx y hy eq =>
    congrArg Subtype.val (el.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) eq)
  have injR : InjOn f R := fun x hx y hy eq =>
    congrArg Subtype.val (er.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) eq)
  have left (y) (yl : y ∈ L) : f y ∈ e '' leftSheet alpha := by
    rw [← leq]
    exact mem_image_of_mem f yl
  have sep (x) (xr : x ∈ R) (y) (yl : y ∈ L) : F 1 x ≠ F 1 y := by
    obtain ⟨t,l,v,r,eq⟩ := rep x xr
    obtain ⟨q,hq,ey⟩ := left y yl
    intro bad
    rw [form 1 x xr t l v r eq,off 1 y (Set.disjoint_left.mp dis yl),← ey] at bad
    have eq' := e.injOn (inside 1 (by simp) t l v r) (ls hq) bad
    have vz : v = 0 := (congrArg (fun z : ProductSpace m => z.2.2) eq').trans (mem_singleton_iff.mp hq.2.2)
    obtain ⟨u,_,eu⟩ := hq.1
    have hzero : g t + 1*h t*ρ v = 0 :=
      (congrArg (fun z => z.1.2) eq').trans (congrArg Prod.snd eu.symm)
    rw [vz,r0,one_mul,mul_one] at hzero
    exact (hp t l).ne' hzero
  have injF : InjOn (F 1) R := by
    intro x xr y yr bad
    obtain ⟨t,l,v,r,eq⟩ := rep x xr
    obtain ⟨u,i,w,j,ey⟩ := rep y yr
    rw [form 1 x xr t l v r eq,form 1 y yr u i w j ey] at bad
    have same := e.injOn (inside 1 (by simp) t l v r) (inside 1 (by simp) u i w j) bad
    have te : t = u := congrArg (fun z => z.1.1) same
    have ve : v = w := congrArg (fun z : ProductSpace m => z.2.2) same
    apply injR xr yr
    rw [eq,ey,te,ve]
  refine ⟨h,ρ,F,hd,hc,ht,hn,hp,rd,rc,rt,rr,r0,?_,ini,?_,?_⟩
  · intro s hs
    refine ⟨?_,off s,form s,?_⟩
    · apply glue (e := e) (R := R) (s := s) hf chart hd rd
      · intro x xr
        obtain ⟨t,l,v,r,eq⟩ := rep x xr
        rw [eq,e.left_inv (gs t l v r)]
        exact ⟨e.map_source (gs t l v r),inside s hs t l v r⟩
      · exact fun x xr => ite_eq_left xr
      let G : ℝ × NormalBlock m → ProductSpace m := fun z => graph g z.1 z.2
      let D := tsupport h ×ˢ tsupport ρ
      have cg : ContinuousOn G D := by
        have c : ContinuousOn (fun z : ℝ × NormalBlock m => g z.1) D :=
          p.2.2.2.1.continuousOn.comp continuous_fst.continuousOn (fun _ hz => ht hz.1)
        exact (continuous_fst.continuousOn.prodMk c).prodMk
          (continuousOn_const.prodMk continuous_snd.continuousOn)
      have ce : ContinuousOn (e ∘ G) D := e.continuousOn.comp cg
        (fun z hz => gs _ (ht hz.1) _ (vd hz.2))
      have cl := closedPiece er ((IsCompact.prod hc rc).image_of_continuousOn ce)
        (by rintro _ ⟨⟨t,v⟩,hv,rfl⟩; exact gr t (ht hv.1) v (vd hv.2))
      intro x
      by_cases hx : x ∈ R ∩ f ⁻¹' ((e ∘ G) '' D)
      · left
        obtain ⟨xr,⟨t,v⟩,hv,eq⟩ := hx
        change e (graph g t v) = f x at eq
        have src := gs t (ht hv.1) v (vd hv.2)
        apply rightOpen (continuous_iff_continuousAt.mpr (fun x => (hf.1 x).1))
          dis el leq ls vo iso xr
        · rw [← eq]
          simpa [graph,beta] using (show e ((t,g t + 0*h t*ρ v),0,v) ∈ V from
            (sweep 0 (by simp) t hv.1 v hv.2).2.2)
        · rw [← eq]; exact e.map_source src
        · rw [← eq,e.left_inv src]; exact ht hv.1
      right
      filter_upwards [cl.isOpen_compl.mem_nhds hx] with y hy
      by_cases yr : y ∈ R
      · obtain ⟨t,l,v,r,eq⟩ := rep y yr
        have n : ¬(t ∈ tsupport h ∧ v ∈ tsupport ρ) :=
          fun hz => hy ⟨yr,(t,v),hz,eq.symm⟩
        rw [form s y yr t l v r eq,unchanged n,eq]
      exact off s y yr
    · intro t l v r
      have k := sweep s hs t l v r
      exact ⟨k.1,k.2.1,fun y hy => iso (show f y ∈ V by rw [show f y = _ from hy]; exact k.2.2)⟩
  · apply pairCriterion (off 1) _ _ _ sep injL injR
    · intro x xr y eq
      by_cases yr : y ∈ R
      · exact .inl (injF xr yr eq)
      right
      refine ⟨?_,off 1 y yr⟩
      by_contra n
      have yy : f y ∈ V := by rw [← off 1 y yr,← eq]; exact (active x n).2.1
      exact sep x xr y ((iso (show y ∈ f ⁻¹' V from yy)).resolve_right yr) eq
    · intro x xr y eq
      by_cases yr : y ∈ R
      · exact .inl (injR xr yr eq)
      by_cases n : F 1 x = f x
      · exact .inr (.inr (.inr n))
      have yy : f y ∈ V := by rw [← eq]; exact (active x n).2.2
      obtain ⟨q,hq,ey⟩ := left y ((iso (show y ∈ f ⁻¹' V from yy)).resolve_right yr)
      obtain ⟨t,l,v,r,ex⟩ := rep x xr
      have same := e.injOn (gs t l v r) (ls hq) (ex.symm.trans (eq.trans ey.symm))
      have vz : v = 0 := (congrArg (fun z : ProductSpace m => z.2.2) same).trans (mem_singleton_iff.mp hq.2.2)
      obtain ⟨u,_,eu⟩ := hq.1
      have gz : g t = 0 := (congrArg (fun z => z.1.2) same).trans (congrArg Prod.snd eu.symm)
      have cross : f x = e (alpha t,0,0) := by simp [ex,graph,alpha,beta,gz,vz]
      rcases (DWhitneyChart.zero_iff p l).mp gz with rfl|rfl
      · exact .inr (.inl cross)
      exact .inr (.inr (.inl cross))
    · intro x hx
      apply iso
      change f x ∈ V
      obtain ⟨_,hab,_,_,ha,hb,_⟩ := p
      rcases hx with ha'|hb'
      · rw [ha']
        exact vc ⟨(alpha a,0,0),⟨⟨left_mem_Icc.mpr hab.le,ha.le,le_rfl⟩,rfl⟩,rfl⟩
      rw [hb']
      exact vc ⟨(alpha b,0,0),⟨⟨right_mem_Icc.mpr hab.le,hb.le,le_rfl⟩,rfl⟩,rfl⟩
  · intro t ht'
    have k : t ∈ times ∧ g t = 0 := by
      have sub' := timeSub p
      obtain ⟨_,hab,_,_,ha,hb,_⟩ := p
      rcases ht' with rfl|ht'
      · exact ⟨sub' (left_mem_Icc.mpr hab.le),ha⟩
      rw [mem_singleton_iff] at ht'
      subst t
      exact ⟨sub' (right_mem_Icc.mpr hab.le),hb⟩
    have l : e (alpha t,0,0) ∈ f '' L := by
      rw [leq]
      exact ⟨(alpha t,0,0),⟨⟨t,k.1,rfl⟩,z,rfl⟩,rfl⟩
    obtain ⟨x,xl,ex⟩ := l
    obtain ⟨y,yr,ey⟩ := gr t k.1 0 z
    refine ⟨x,xl,y,yr,⟨fun eq => Set.disjoint_left.mp dis xl (eq.symm ▸ yr),?_⟩,ex⟩
    simp [ex,ey,graph,alpha,beta,k.2]

end JointTopology.WhitneyMove
