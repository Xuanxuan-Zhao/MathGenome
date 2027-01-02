import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddNullCollars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars

noncomputable section
open scoped Manifold Topology ContDiff Classical
open Set Filter IndexGeometry.GEO12 IndexGeometry.TOP05.CollarSpec
open IndexGeometry.TOP05.Collars SmoothManifolds.CollarData SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.OddNullCollars
open Geometry
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {P M : Space} (j : BoundaryMarking P M) (c : IndexGeometry.TOP05.CollarSpec.Collar M)

def point (x : P) : Boundary M := ⟨j.incl x, by
  obtain ⟨U,_,h⟩ := j.face
  rw [show Boundary M = M.model.boundary M from (Atlas.boundary M).symm]
  exact (h ▸ (mem_range_self x : j.incl x ∈ range j.incl) :
    j.incl x ∈ U ∩ M.model.boundary M).2⟩

theorem point_open : Topology.IsOpenEmbedding (point j) := by
  refine ⟨j.embedding.2.codRestrict _ (fun x => (point j x).property), ?_⟩
  obtain ⟨U,ho,h⟩ := j.face
  have eq : range (point j) = Subtype.val ⁻¹' U := by
    ext q
    have hq : q.val ∈ M.model.boundary M := by rw [Atlas.boundary]; exact q.property
    have hu : q.val ∈ range j.incl ↔ q.val ∈ U := by rw [h,mem_inter_iff,and_iff_left hq]
    rw [mem_preimage, ← hu]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,congrArg Subtype.val hx⟩,
      fun ⟨x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩
  rw [eq]
  exact ho.preimage continuous_subtype_val

def strip (z : P × CollarTime) : M := atTime c (point j z.1) z.2

theorem strip_open : Topology.IsOpenEmbedding (strip j c) :=
  c.isOpen_neighborhood.isOpenEmbedding_subtypeVal.comp
    (c.toHomeomorph.isOpenEmbedding.comp ((point_open j).prodMap Topology.IsOpenEmbedding.id))

def time (t : ℝ) : CollarTime := if h : t ∈ Ico (0:ℝ) 1 then ⟨t,h⟩ else timeZero

def enter (z : P × ℝ) : M := strip j c (z.1,time z.2)

theorem enter_eq (x : P) (t : CollarTime) : enter j c (x,t.val) = strip j c (x,t) := by
  simp [enter,time,t.property]

def base (x : P) (y : P) : Horiz M :=
  fun i => extChartAt M.model (j.incl x) (j.incl y) ⟨i.val,i.isLt.trans_le (Nat.sub_le _ _)⟩

theorem base_smooth (x : P) : ContMDiffAt P.model 𝓘(ℝ,Horiz M) ∞ (base j x) x := by
  apply contMDiffAt_pi_module_iff.mpr
  intro i
  have h : ContMDiffAt P.model 𝓘(ℝ,Euclidean M.dim) ∞
      (extChartAt M.model (j.incl x) ∘ j.incl) x :=
    contMDiffAt_extChartAt.comp x (j.embedding.1.1 x)
  exact contMDiffAt_pi_module_iff.mp h ⟨i.val,i.isLt.trans_le (Nat.sub_le _ _)⟩

theorem coords (x y : P) (t : CollarTime) :
    collarCoordinates (chartAt (CSpace M) (j.incl x))
      (S := M.presentation) (point j y,t) = joinTime (base j x y,t.val) := by
  unfold base
  rw [ext_value]
  rfl

include c in
theorem base_inj (x : P) :
    Function.Injective (mfderiv P.model 𝓘(ℝ,Horiz M) (base j x) x) := by
  let e := chartAt (CSpace M) (j.incl x)
  have he := M.compatible (chart_mem_atlas (CSpace M) (j.incl x))
  obtain ⟨A,ho,ha,F,hF,eq⟩ := c.smooth_forward e e he he (point j x,timeZero)
    (mem_chart_source _ _) (by rw [c.zero_section]; exact mem_chart_source _ _)
  let b := fun v : Horiz M => joinTime (v,(0:ℝ))
  rw [coords] at ha
  change b (base j x x) ∈ A at ha
  have hb : ContDiff ℝ ∞ b := (joinTime_smooth _).comp (contDiff_id.prodMk contDiff_const)
  have hi : Function.Injective (mfderiv P.model 𝓘(ℝ,Euclidean M.dim)
      (extChartAt M.model (j.incl x) ∘ j.incl) x) := by
    rw [mfderiv_comp x (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp))
      ((j.embedding.1.1 x).mdifferentiableAt (by simp)), mfderiv_extChartAt_self]
    exact j.embedding.1.2 x
  apply recover_diff (base_smooth j x) hi (F ∘ b)
    ((hF.contDiffAt (ho.mem_nhds ha)).comp _ hb.contDiffAt)
  have hc := (point_open j).continuous.prodMk (continuous_const (y := timeZero))
  filter_upwards [hc.continuousAt.eventually eq] with y hy
  change F (collarCoordinates (S := M.presentation) e (point j y,timeZero)) = _ at hy
  rw [coords,c.zero_section] at hy
  exact (ext_value _ _).trans hy.symm

abbrev domain (P : Space) : Set (P × ℝ) := {z | z.2 ∈ Ico 0 1}

theorem forward : ContMDiffOn (P.model.prod 𝓘(ℝ)) M.model ∞ (enter j c) (domain P) := by
  intro z hz
  let r := fun y : P × ℝ => (point j y.1,time y.2)
  let w := enter j c z
  let e := chartAt (CSpace M) (j.incl z.1)
  let d := chartAt (CSpace M) w
  have ht (y : P × ℝ) (hy : y ∈ domain P) : (time y.2).val = y.2 := by
    unfold time
    change y.2 ∈ Ico 0 1 at hy
    rw [dite_eq_left hy]
  have htime : Tendsto (fun y : P × ℝ => time y.2) (𝓝[domain P] z) (𝓝 (time z.2)) := by
    rw [tendsto_subtype_rng, ht z hz]
    exact (continuous_snd.continuousWithinAt (x := z) (s := domain P)).tendsto.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (ht y hy).symm)
  have hr : Tendsto r (𝓝[domain P] z) (𝓝 (r z)) :=
    ((point_open j).continuous.comp continuous_fst).continuousWithinAt.tendsto.prodMk_nhds htime
  have hc : Tendsto (enter j c) (𝓝[domain P] z) (𝓝 w) :=
    (continuous_subtype_val.comp c.toHomeomorph.continuous).continuousAt.tendsto.comp hr
  obtain ⟨A,ho,ha,F,hF,eq⟩ := c.smooth_forward e d
    (M.compatible (chart_mem_atlas _ _)) (M.compatible (chart_mem_atlas _ _))
    (r z) (mem_chart_source _ _) (mem_chart_source _ _)
  let g := fun y : P × ℝ => joinTime (base j z.1 y.1,y.2)
  have hcoord (y) (hy : y ∈ domain P) :
      collarCoordinates (S := M.presentation) e (r y) = g y := by
    unfold r
    rw [coords,ht y hy]
  rw [hcoord z hz] at ha
  have hg : ContMDiffAt (P.model.prod 𝓘(ℝ)) 𝓘(ℝ,Euclidean (M.dim-1+1)) ∞ g z :=
    (joinTime_smooth _).contDiffAt.contMDiffAt.comp z
      (((base_smooth j z.1).comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd)
  have hu : ContMDiffWithinAt (P.model.prod 𝓘(ℝ)) 𝓘(ℝ,Euclidean M.dim) ∞
      (extChartAt M.model w ∘ enter j c) (domain P) z := by
    apply ((hF.contDiffAt (ho.mem_nhds ha)).contMDiffAt.comp z hg).contMDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [hr.eventually eq,self_mem_nhdsWithin] with y hy h
      rw [hcoord y h] at hy
      rw [Function.comp_apply,ext_value]
      exact hy.symm
    · have h := eq.self_of_nhds
      dsimp only at h
      rw [hcoord z hz] at h
      rw [Function.comp_apply,ext_value]
      exact h.symm
  apply ((contMDiffWithinAt_extChartAt_symm_range_self (I := M.model) w).comp z hu
    (fun y _ => show extChartAt M.model w (enter j c y) ∈ range M.model from ⟨_,rfl⟩)).congr_of_eventuallyEq
  · filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := M.model) w)] with y hy
    exact ((extChartAt M.model w).left_inv hy).symm
  · exact ((extChartAt M.model w).left_inv (mem_extChartAt_source w)).symm

/- The marking coordinates have a smooth local left inverse at each point. -/
include c in
theorem recover (x : P) :
    ∃ k : Horiz M → P, ContMDiffAt 𝓘(ℝ,Horiz M) P.model ∞ k (base j x x) ∧
      ∀ᶠ y in 𝓝 x, k (base j x y) = y := by
  let e := extChartAt P.model x
  have hx : P.model.IsInteriorPoint x := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    change x ∉ P.model.boundary P
    simp [j.noBoundary]
  have he : ContMDiffAt 𝓘(ℝ,Euclidean P.dim) P.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_range_self x).contMDiffAt
      (range_mem_nhds_isInteriorPoint hx)
  have ex := e.left_inv (mem_extChartAt_source x)
  let f := base j x ∘ e.symm
  have hs := base_smooth j x
  have hf : ContDiffAt ℝ ∞ f (e x) := (hs.comp_of_eq he ex).contDiffAt
  have hi := base_inj j c x
  rw [mfderiv,ite_eq_left (hs.mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx),
    writtenInExtChartAt,extChartAt_model_space_eq_id] at hi
  have inj : Function.Injective (fderiv ℝ f (e x)) := hi
  have bij : Function.Bijective (fderiv ℝ f (e x)) :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ f (e x)).toLinearMap) (by simp [Horiz,Euclidean,j.dim])).mp inj⟩
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ f (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr bij.2)
  have hd : HasFDerivAt f L.toContinuousLinearMap (e x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let u := hf.localInverse hd hn
  refine ⟨e.symm ∘ u, ?_, ?_⟩
  · have eq : f (e x) = base j x x := congrArg (base j x) ex
    rw [← eq]
    exact he.comp_of_eq (hf.to_localInverse hd hn).contMDiffAt
      (hf.localInverse_apply_image hd hn)
  · have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
    filter_upwards [hc.eventually (hf.hasStrictFDerivAt' hd hn).eventually_left_inverse,
      extChartAt_source_mem_nhds (I := P.model) x] with y hy h
    change u (base j x (e.symm (e y))) = e y at hy
    rw [e.left_inv h] at hy
    rw [Function.comp_apply,hy,e.left_inv h]

def patch : TopologicalSpace.Opens M :=
  ⟨range (strip j c),(strip_open j c).isOpen_range⟩

def productHomeo : P × CollarTime ≃ₜ patch j c :=
  (strip_open j c).isEmbedding.toHomeomorph

def forgetTime (z : P × CollarTime) : P × ℝ := (z.1,z.2.val)

theorem inverse : ContMDiff M.model (P.model.prod 𝓘(ℝ)) ∞
    (fun y : patch j c => forgetTime ((productHomeo j c).symm y)) := by
  intro y
  let w := y.val
  let b := (productHomeo j c).symm
  let : Nonempty (P × CollarTime) := ⟨b y⟩
  let u := Function.invFun (strip j c)
  have eq : strip j c ∘ u =ᶠ[𝓝 w] id := by
    filter_upwards [(patch j c).isOpen.mem_nhds y.property] with v hv
    exact Function.invFun_eq hv
  have hu : ContinuousAt u w :=
    (strip_open j c).isEmbedding.isInducing.continuousAt_iff.mpr
      (continuousAt_id.congr_of_eventuallyEq eq)
  let r := fun v => (point j (u v).1,(u v).2)
  have hr : ContinuousAt r w :=
    ((point_open j).continuous.continuousAt.comp hu.fst).prodMk hu.snd
  have hs := (tuple_regular c r hr eq).1
  let x := (u w).1
  let H := fun v => (base j x (u v).1,(u v).2.val)
  have hH : ContMDiffAt M.model 𝓘(ℝ,Horiz M × ℝ) ∞ H w := by
    apply ((Atlas.splitLast (M.dim-1)).contDiff.contDiffAt.contMDiffAt.comp w hs).congr_of_eventuallyEq
    filter_upwards with v
    change H v = Atlas.splitLast _ (collarCoordinates (S := M.presentation)
      (chartAt (CSpace M) (j.incl x)) (point j (u v).1,(u v).2))
    rw [coords]
    exact ((Atlas.splitLast _).apply_symm_apply (H v)).symm
  obtain ⟨k,hk,ek⟩ := recover j c x
  have h1 : ContMDiffAt M.model 𝓘(ℝ,Horiz M) ∞ (Prod.fst ∘ H) w :=
    contDiff_fst.contDiffAt.contMDiffAt.comp w hH
  have h2 : ContMDiffAt M.model 𝓘(ℝ) ∞ (Prod.snd ∘ H) w :=
    contDiff_snd.contDiffAt.contMDiffAt.comp w hH
  have hp : ContMDiffAt M.model P.model ∞ (Prod.fst ∘ u) w := by
    apply (hk.comp w h1).congr_of_eventuallyEq
    filter_upwards [hu.fst.eventually ek] with v hv
    exact hv.symm
  have hf : ContMDiffAt M.model (P.model.prod 𝓘(ℝ)) ∞ (forgetTime ∘ u) w :=
    hp.prodMk h2
  apply ((contMDiffAt_subtype_iff (U := patch j c) (x := y)).mpr hf).congr_of_eventuallyEq
  filter_upwards with z
  apply congrArg forgetTime
  apply (strip_open j c).injective
  exact (congrArg Subtype.val ((productHomeo j c).apply_symm_apply z)).trans
    (Function.invFun_eq z.property).symm

theorem inside (x : P) (t : CollarTime) (ht : 0 < t.val) :
    strip j c (x,t) ∈ M.model.interior M := by
  apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  change strip j c (x,t) ∉ M.model.boundary M
  rw [Atlas.boundary]
  intro h
  let q : Boundary M := ⟨_,h⟩
  have e : (point j x,t) = (q,timeZero) :=
    c.toHomeomorph.injective (Subtype.ext (c.zero_section q).symm)
  exact ht.ne (congrArg (fun p : CollarSource M.presentation => p.2.val) e.symm)

theorem existence : OddNullCollarsSpec.existence := by
  intro P M j
  obtain ⟨c⟩ := collars M
  have into (p : P × ℝ) (_ : p.2 ∈ Ico 0 1) : enter j c p ∈ patch j c :=
    ⟨(p.1,time p.2),rfl⟩
  refine ⟨⟨1,zero_lt_one,enter j c,?_,forward j c,patch j c,into,?_,
    (fun y => forgetTime ((productHomeo j c).symm y)),inverse j c,
    (fun y => ((productHomeo j c).symm y).2.property),?_,?_⟩⟩
  · intro x
    exact (enter_eq j c x timeZero).trans (c.zero_section (point j x))
  · intro p h
    let t : CollarTime := ⟨p.2,h.1.le,h.2⟩
    exact (enter_eq j c p.1 t).symm ▸ inside j c p.1 t h.1
  · intro p h
    change forgetTime ((productHomeo j c).symm ((productHomeo j c) (p.1,time p.2))) = p
    rw [Homeomorph.symm_apply_apply]
    simp [forgetTime,time,h]
  · intro y
    let z := (productHomeo j c).symm y
    exact (enter_eq j c z.1 z.2).trans
      (congrArg Subtype.val ((productHomeo j c).apply_symm_apply y))

end IndexGeometry.TOP08.OddNullCollars
