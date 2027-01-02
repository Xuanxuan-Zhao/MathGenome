import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CollarTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CollarVertical
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Tube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.NormalDifferential
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleTubularGlobalization
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatTubularNeighborhood
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedTube

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MapClassData SmoothManifolds.PartitionData
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.NormalSplitting
open Specs.Geo0702.Focal.NormalDifferential
open P202.MetricData Set Filter
open scoped Topology
namespace IndexGeometry.GEO12.Support.Tube
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Specs.IndexGeometry.GEO12.Tube

theorem euclidean : Specs.IndexGeometry.GEO12.Tube.euclidean :=
  SmoothManifolds.EuclideanTubular.euclidean_tubular

theorem neat : Specs.IndexGeometry.GEO12.Tube.neat :=
  Geo06.NeatTubularNeighborhood.neat_tubular

theorem framed : Specs.IndexGeometry.GEO12.Tube.framed :=
  ⟨JointTopology.framedDiskEmbedding, JointTopology.restrictFramedTube⟩

private theorem lowerBound {X : Type} [TopologicalSpace X] [CompactSpace X]
    (r : X → ℝ) (hr : Continuous r) (hp : ∀ p, 0 < r p) :
    ∃ c : ℝ, 0 < c ∧ ∀ p, c < r p := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨1, one_pos, fun p => isEmptyElim p⟩
  | inr h =>
    obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hr.continuousOn
    exact ⟨r p / 2, half_pos (hp p), fun x =>
      (half_lt_self (hp p)).trans_le (hm (mem_univ x))⟩

open SmoothManifolds.BundleTubularGlobalization

theorem exponentialTube : Specs.IndexGeometry.GEO12.Tube.exponentialTube := by
  intro n m X Y _ _ S T f h hf hnm
  obtain ⟨i⟩ := (P202.Geometry.SmoothMetrics.smoothImmersion_iff S T f).mpr
    ⟨hf.1,hf.2.2.1⟩
  obtain ⟨g,hg⟩ := P202.Geometry.SmoothMetrics.pullback_metric S T f i h
  obtain ⟨G⟩ := Geo0702.Immersion.ImmersionData.geometry_exists i g h
    (fun p v w => (hg p v w).symm)
  have emb := SmoothManifolds.SliceStructures.isEmbedding_of_range_homeomorph hf.2.2.2
  let D : EmbeddedSubmanifold S T f g h := ⟨hnm,i,emb,G⟩
  let := (normalBundle D).topology
  have hd := Geo0702.Focal.NormalDifferential.exp_zero_differential D
  refine ⟨g,D,Geo0702.Focal.NormalSplitting.splitting_exists D,hd,?_⟩
  intro U hU hsub
  have hz (p : X) : normalExp D (zeroNormal D p) = f p := (hd p).2.choose
  let A := normalExponentialDomain D ∩ normalExp D ⁻¹' U
  have hs : ManifoldSmoothOn (normalManifold D).smoothStructure.val T.smoothStructure.val
      (normalExp D) A := fun z h => (Geo0702.Focal.NormalDifferential.exp_smooth D).2 z h.1
  have loc : ∀ x ∈ range (zeroNormal D), ∃ e : OpenPartialHomeomorph (NormalVector D) Y,
      x ∈ e.source ∧ e.source ⊆ A ∧ EqOn e (normalExp D) e.source ∧
      ManifoldSmoothOn T.smoothStructure.val (normalManifold D).smoothStructure.val
        e.symm e.target := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨e,hp,he,eq,_,hi⟩ :=
      Geo0702.Focal.NormalDifferential.exp_zero_local_diffeomorphism D p
    refine ⟨(e.symm.restrOpen U hU).symm, ⟨hp,?_⟩, ?_, fun _ hx => eq hx.1,
      fun y hy => hi y hy.1⟩
    · change e (zeroNormal D p) ∈ U
      rw [eq hp,hz]
      exact hsub ⟨p,rfl⟩
    · intro z hz
      exact ⟨he hz.1, show normalExp D z ∈ U by rw [← eq hz.1]; exact hz.2⟩
  obtain ⟨O,ho,hzo,hoa,hso,hlo⟩ :=
    SmoothManifolds.TubularLocalGeometry.local_inverse_locus _ _ _ _ _ hs loc
  obtain ⟨V,W,hV,hW,e,hvo,hzv,hw,he,hfwd,hb,_⟩ :=
    bundle_tubular_globalization S T (normalBundle D).bundle f O (normalExp D)
      emb ho (fun p => hzo ⟨p,rfl⟩) hz hso hlo
  refine ⟨V,W,hV,hW,e,fun _ hx => (hoa (hvo hx)).1,hw,?_,he,hfwd,hb,?_⟩
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    have eq : normalExp D x.val = y := (he x).symm.trans (congrArg Subtype.val hx)
    exact eq ▸ (show normalExp D x.val ∈ U from (hoa (hvo x.property)).2)
  obtain ⟨r,hr,hp,hopen,hzero,hsub'⟩ :=
    Geo06.BundleDiscShrinking.exists_smooth_disc_neighborhood D.geometry.normalMetric V hV hzv
  refine ⟨r,hr,hp,?_,?_⟩
  · intro hc
    exact lowerBound r (continuous_iff_continuousAt.mpr fun p =>
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hr p)).1) hp
  · have eq (z : NormalVector D) :
        squaredLength D z = D.geometry.normalMetric.form z.proj z.snd z.snd :=
      (D.geometry.normalForm z.proj z.snd z.snd).symm
    simp only [eq]
    exact ⟨hopen,hzero,hsub'⟩

/-- Smoothness descends to smaller open sets on both sides. -/
private theorem smoothSmaller {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {U A : Set X} {V B : Set Y} {hu : IsOpen U} {hv : IsOpen V}
    {f : U → V} (hf : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hu)
      (openSubsetAtlas T.smoothStructure.val V hv) f)
    (ha : IsOpen A) (hb : IsOpen B) (sub : A ⊆ U) (g : A → B)
    (eq : ∀ x, (g x).val = (f ⟨x.val,sub x.property⟩).val) :
    ManifoldSmooth (openSubsetAtlas S.smoothStructure.val A ha)
      (openSubsetAtlas T.smoothStructure.val B hb) g := by
  let i : A → U := fun x => ⟨x.val,sub x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  intro x
  apply smoothAt_codRestrict hb
  rw [show (fun y => (g y).val) = fun y => (f (i y)).val from funext eq]
  refine ⟨continuous_subtype_val.continuousAt.comp ((hf (i x)).1.comp hi.continuousAt),?_⟩
  rintro _ ⟨_,c,hc,rfl⟩ d hd hx hy
  let c' := c.subtypeRestr (s := ⟨U,hu⟩) ⟨i x⟩
  let d' := d.subtypeRestr (s := ⟨V,hv⟩) ⟨f (i x)⟩
  exact SmoothManifolds.LocalCoordinateExtension.precomp
    ((hf (i x)).2 c' ⟨⟨i x⟩,c,hc,rfl⟩ d' ⟨⟨f (i x)⟩,d,hd,rfl⟩ hx
      (by simpa only [d', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hy))
    (hi.continuousAt (x := x)) rfl

/-- Restrict the ambient diffeomorphism to the actual open disk bundle.
This also works for the variable radius on a noncompact base. -/
theorem diskRestriction {n m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {f : X → Y} {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {U : Set Y} (ht : OnDisk D U) :
    let := (normalBundle D).topology
    ∃ r : X → ℝ, ScalarSmooth S.smoothStructure.val r ∧ (∀ p, 0 < r p) ∧
      (CompactSpace X → ∃ c : ℝ, 0 < c ∧ ∀ p, c < r p) ∧
      let A := {z : NormalVector D | Real.sqrt (squaredLength D z) < r z.proj}
      ∃ (W : Set Y) (hA : IsOpen A) (hW : IsOpen W) (e : A ≃ₜ W),
        A ⊆ normalExponentialDomain D ∧ range f ⊆ W ∧ W ⊆ U ∧
        (∀ z : A, (e z).val = normalExp D z.val) ∧
        ManifoldSmooth (openSubsetAtlas (normalManifold D).smoothStructure.val A hA)
          (openSubsetAtlas T.smoothStructure.val W hW) e ∧
        ManifoldSmooth (openSubsetAtlas T.smoothStructure.val W hW)
          (openSubsetAtlas (normalManifold D).smoothStructure.val A hA) e.symm := by
  let := (normalBundle D).topology
  obtain ⟨V,W,hV,hW,e,hdom,_,hU,he,hf,hi,r,hr,hp,hc,ha,hz,hsub⟩ := ht
  let A := {z : NormalVector D | Real.sqrt (squaredLength D z) < r z.proj}
  let B := (Subtype.val : W → Y) '' (e '' (Subtype.val ⁻¹' A))
  have hb : IsOpen B := hW.isOpenMap_subtype_val _ (e.isOpenMap _ (ha.preimage continuous_subtype_val))
  have sub : B ⊆ W := by rintro _ ⟨y,_,rfl⟩; exact y.property
  let i : A → V := fun x => ⟨x.val,hsub x.property⟩
  let j : B → W := fun y => ⟨y.val,sub y.property⟩
  let F : A → B := fun x => ⟨(e (i x)).val,⟨e (i x),⟨i x,x.property,rfl⟩,rfl⟩⟩
  have hinv (y : B) : (e.symm (j y)).val ∈ A := by
    obtain ⟨x,hx,eq⟩ := y.property
    rw [show j y = x from Subtype.ext eq.symm]
    rw [e.image_eq_preimage_symm] at hx
    exact hx
  let G : B → A := fun y => ⟨(e.symm (j y)).val,hinv y⟩
  have hF := smoothSmaller hf ha hb hsub F (fun _ => rfl)
  have hG := smoothSmaller hi hb ha sub G (fun _ => rfl)
  let H : A ≃ₜ B :=
    ⟨⟨F,G,fun x => Subtype.ext (congrArg (Subtype.val : V → _) (e.symm_apply_apply (i x))),
      fun y => Subtype.ext (congrArg (Subtype.val : W → _) (e.apply_symm_apply (j y)))⟩,
      continuous_iff_continuousAt.mpr (fun x => (hF x).1),
      continuous_iff_continuousAt.mpr (fun y => (hG y).1)⟩
  refine ⟨r,hr,hp,hc,B,ha,hb,H,hsub.trans hdom,?_,sub.trans hU,fun x => he (i x),hF,hG⟩
  rintro _ ⟨p,rfl⟩
  let z : A := ⟨zeroNormal D p,hz p⟩
  have eq : (H z).val = f p := (he (i z)).trans
    (Geo0702.Focal.NormalDifferential.exp_zero_differential D p).2.choose
  exact eq ▸ (H z).property

open private local_diffeomorphism_of_germ from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.NormalDifferential

theorem openImage : Specs.IndexGeometry.GEO12.Tube.openImage := by
  intro n m X Y _ _ S T f hf hmn
  obtain ⟨i⟩ := (P202.Geometry.SmoothMetrics.smoothImmersion_iff S T f).mpr
    ⟨hf.1,hf.2.2.1⟩
  have loc (x : X) : ∃ e : OpenPartialHomeomorph X Y,
      x ∈ e.source ∧ EqOn e f e.source ∧
      ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val e.symm e.target := by
    let := SmoothManifolds.ConstantRankBundles.finite_fiber (P202.ConnectionData.tangentBundle S) x
    let := SmoothManifolds.ConstantRankBundles.finite_fiber (P202.ConnectionData.tangentBundle T) (f x)
    have ha := SmoothManifolds.ConstantRankBundles.finrank_fiber
      (P202.ConnectionData.tangentBundle S) x
    have hb := SmoothManifolds.ConstantRankBundles.finrank_fiber
      (P202.ConnectionData.tangentBundle T) (f x)
    have he := LinearMap.finrank_le_finrank_of_injective (i.injective x)
    have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := i.differential x) (le_antisymm he (hb.trans_le (hmn.trans ha.ge)))).mp (i.injective x)
    obtain ⟨e,hx,_,eq,_,hi⟩ := local_diffeomorphism_of_germ S T isOpen_univ
      (mem_univ x) i.smooth (Filter.EventuallyEq.refl _ _) _ (i.isDifferential x)
      ⟨i.injective x,bij⟩
    exact ⟨e,hx,eq,hi⟩
  have ho : IsOpen (range f) := by
    rw [← image_univ]
    apply open_image_of_local_inverses f univ _ isOpen_univ (Subset.rfl)
    intro x _
    obtain ⟨e,hx,eq,_⟩ := loc x
    exact ⟨e,hx,eq⟩
  obtain ⟨e,he⟩ := hf.2.2.2
  refine ⟨ho,e,he,?_⟩
  intro y
  obtain ⟨d,hy,eq,hi⟩ := loc (e.symm y)
  have h (z : range f) (hz : e.symm z ∈ d.source) : d (e.symm z) = z.val :=
    (eq hz).trans ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply z)))
  have hy' : y.val ∈ d.target := h y hy ▸ d.map_source hy
  apply SmoothManifolds.manifoldContDiffAt_congr (smoothAt_domRestrict ho (hi y.val hy'))
  filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hy)]
    with z hz
  exact (congrArg d.symm (h z hz).symm).trans (d.left_inv hz)

private theorem idEmbedding {n : ℕ} {a b : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X] (S : SmoothManifold n a X) (T : SmoothManifold n b X)
    (h : IsSmoothMap S T id) (k : IsSmoothMap T S id) : IsSmoothEmbedding S T id := by
  let d : Diffeomorph S.smoothStructure.val T.smoothStructure.val := ⟨Equiv.refl X,h,k⟩
  refine ⟨h,Function.injective_id,?_,Topology.IsEmbedding.id.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨e,he⟩ := SmoothManifolds.differential_diffeomorph S T d x
  exact (SmoothManifolds.MapClasses.smooth_tangent_invariants S T id h x
    e.toLinearMap he).2.1.mpr e.injective

open Atlas

theorem presentations : Specs.IndexGeometry.GEO12.Tube.presentations := by
  intro M N f h hm hn hf
  have empty : SmoothManifolds.intrinsicBoundary M.presentation = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hc := SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)
    have hsub : range M.model ⊆ modelSet M.dim M.kind := by
      rintro _ ⟨z,rfl⟩
      rw [M.inclusion]
      exact z.property
    apply (SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mp (hc.mp hx)
    apply interior_mono hsub
    rw [← AtlasComparison.extValue]
    exact (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr (show x ∉ M.model.boundary M by simp [hm])
  obtain ⟨S,hS,hS'⟩ :=
    SmoothManifolds.exists_boundaryless_euclidean_smoothManifold M.presentation empty
  obtain ⟨T,g,_,_,_,e,hT,hT',he,hg,_⟩ := Geodesics.boundaryless N h hn
  refine ⟨S,T,g,e,hS,hS',hT,hT',he,hg,?_⟩
  have H := (AtlasComparison.maps M N f).mp hf.1.1
  have emb : IsSmoothEmbedding M.presentation N.presentation f := by
    refine ⟨H,hf.2.injective,?_,hf.2.toHomeomorph,fun _ => rfl⟩
    intro p
    apply (SmoothManifolds.MapClasses.smooth_tangent_invariants _ _ _ H p _
      (SmoothManifolds.differential_spec _ _ _ H p)).2.1.mpr
    intro u v
    obtain ⟨a,rfl⟩ := (tangentEquiv M p).surjective u
    obtain ⟨b,rfl⟩ := (tangentEquiv M p).surjective v
    rw [← AtlasComparison.differentialComparison,← AtlasComparison.differentialComparison]
    exact fun h => congrArg _ (hf.1.2 p ((tangentEquiv N (f p)).injective h))
  exact SmoothManifolds.TransversePreimage.smoothEmbedding_comp S N.presentation T _ id
    (SmoothManifolds.TransversePreimage.smoothEmbedding_comp S M.presentation N.presentation id f
      (idEmbedding _ _ hS' hS) emb) (idEmbedding _ _ hT hT')

open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
open SmoothManifolds.EuclideanTubular SmoothManifolds.FiniteRegularityData

private theorem minimizer_normal {n q : ℕ} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold q .euclidean (Euclidean q))
    (ht : euclideanChart q ∈ T.smoothStructure.val)
    (j : X → Euclidean q) (hj : IsSmoothEmbedding S T j)
    (y : Euclidean q) (p : X)
    (hp : ∀ x, (y - j p) ⬝ᵥ (y - j p) ≤ (y - j x) ⬝ᵥ (y - j x)) :
    y - j p ∈ normalFiber S j p := by
  let e := tangentChart S p
  have he := mem_tangentChart_source S p
  have hd := (hj.1 p).2 e (tangentChart_mem S p) (euclideanChart q) ht he (mem_univ _)
  let L := chartDerivative e (euclideanChart q) j p
  obtain ⟨F,hF,eq⟩ := SmoothManifolds.FiniteRegularity.chartDerivative_exists
    ⊤ le_top e (euclideanChart q) j p hd
  change (fun x => F (e x).val) =ᶠ[𝓝 p] j at eq
  let a := (e p).val
  have ha : F a = j p := eq.eq_of_nhds
  let u : Euclidean n → ModelSpace n .euclidean := fun v => ⟨v,mem_univ _⟩
  have hu : Continuous u := continuous_id.subtype_mk _
  have htu : Tendsto (e.symm ∘ u) (𝓝 a) (𝓝 p) := by
    have h : ContinuousAt e.symm (e p) :=
      e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source he))
    have H : ContinuousAt (e.symm ∘ u) a := h.comp (f := u) (x := a) (hu.continuousAt (x := a))
    simpa only [ContinuousAt,Function.comp_apply,show u a = e p from rfl,e.left_inv he] using H
  let c (i : Fin q) (v : Euclidean n) := y i - F v i
  have hm : IsLocalMin (∑ i, c i * c i) a := by
    filter_upwards [htu.eventually eq, hu.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (show u a ∈ e.target from e.map_source he))] with v hv hv'
    change F (e (e.symm (u v))).val = j (e.symm (u v)) at hv
    rw [e.right_inv hv'] at hv
    change F v = _ at hv
    simp only [Finset.sum_apply, Pi.mul_apply, c, ha, hv]
    exact hp _
  have hc (i : Fin q) : HasFDerivAt (c i) (-((ContinuousLinearMap.proj i).comp L)) a :=
    by
      have h : HasFDerivAt (fun v : Euclidean q => v i) (ContinuousLinearMap.proj (R := ℝ) i) (F a) := hasFDerivAt_apply (𝕜 := ℝ) i (F a)
      exact (h.comp a hF).const_sub (y i)
  have hh := hm.hasFDerivAt_eq_zero (HasFDerivAt.sum (u := Finset.univ)
    (fun i _ => (hc i).mul (hc i)))
  rintro _ ⟨v,rfl⟩
  change (y - j p) ⬝ᵥ L v = 0
  have hh' := DFunLike.congr_fun hh v
  simp only [_root_.sum_apply,_root_.add_apply,
    _root_.smul_apply,_root_.neg_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, c, ha, _root_.zero_apply,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hh'
  unfold dotProduct
  simp only [Pi.sub_apply]
  linarith

theorem nearest : Specs.IndexGeometry.GEO12.Tube.nearest := by
  intro n q X _ _ S T ht j hj
  obtain ⟨N,_,V,W,hV,hW,e,hz,_,he,hw,_,_,r,_,hr,hr',_⟩ := euclidean S T ht j hj
  obtain ⟨A,hA,hAV⟩ := isOpen_induced_iff.mp hV
  let d (y : Euclidean q) (p : X) := (y - j p) ⬝ᵥ (y - j p)
  have hc : Continuous j := continuous_iff_continuousAt.mpr fun x => (hj.1 x).1
  have hd : Continuous (fun z : Euclidean q × X => d z.1 z.2) := by
    unfold d dotProduct
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.sub (hc.comp continuous_snd))).mul
        ((continuous_apply i).comp (continuous_fst.sub (hc.comp continuous_snd)))
  let bad := {z : Euclidean q × X | (∀ p, d z.1 z.2 ≤ d z.1 p) ∧ (z.2,z.1 - j z.2) ∉ A}
  have hb : IsClosed bad := by
    have hall : IsClosed {z : Euclidean q × X | ∀ p, d z.1 z.2 ≤ d z.1 p} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun p => isClosed_le hd
        (hd.comp (continuous_fst.prodMk (continuous_const (y := p))))
    exact hall.inter (hA.isClosed_compl.preimage
      (continuous_snd.prodMk (continuous_fst.sub (hc.comp continuous_snd))))
  let U := W ∩ (Prod.fst '' bad)ᶜ
  have hu : IsOpen U := hW.inter (isClosedMap_fst_of_compactSpace bad hb).isOpen_compl
  let k : U → W := fun z => ⟨z.val,z.property.1⟩
  refine ⟨U,hu,r ∘ k,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨hw ⟨x,rfl⟩,?_⟩
    rintro ⟨⟨y,p⟩,⟨hm,hn⟩,hy⟩
    change y = j x at hy
    subst y
    have le : d (j x) p ≤ 0 := by simpa [d] using hm x
    have nn : 0 ≤ d (j x) p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have eq := dotProduct_self_eq_zero.mp (le_antisymm le nn)
    apply hn
    change (p,j x - j p) ∈ A
    rw [eq]
    exact show normalZero S j p ∈ Subtype.val ⁻¹' A from hAV.symm ▸ hz p
  · intro z
    have hk : Continuous k := continuous_subtype_val.subtype_mk _
    refine ⟨(hr (k z)).1.comp hk.continuousAt,?_⟩
    rintro _ ⟨_,c,hc',rfl⟩ b hb' hz' hzr
    let c' := c.subtypeRestr (s := ⟨W,hW⟩) ⟨k z⟩
    obtain ⟨D,hD,hzD,F,hF,eq⟩ := (hr (k z)).2 c' ⟨⟨k z⟩,c,hc',rfl⟩ b hb' hz' hzr
    exact ⟨D,hD,hzD,F,hF,eq.comp_tendsto hk.continuousAt⟩
  · intro y
    have unique (p : X) (hp : ∀ x, d y.val p ≤ d y.val x) : p = r (k y) := by
      let z : NormalTotal S j := ⟨(p,y.val - j p),minimizer_normal S T ht j hj y.val p hp⟩
      have hv : z ∈ V := by
        rw [← hAV]
        by_contra hn
        exact y.property.2 ⟨(y.val,p),⟨hp,hn⟩,rfl⟩
      have eq : e ⟨z,hv⟩ = k y := Subtype.ext ((he _).trans (show j p + (y.val - j p) = y.val by abel))
      rw [hr',← eq,e.symm_apply_apply]
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn (show (univ : Set X).Nonempty from ⟨r (k y),mem_univ _⟩)
      (hd.comp ((continuous_const (y := y.val)).prodMk continuous_id)).continuousOn
    have hm : ∀ x, d y.val p ≤ d y.val x := fun x => hp (mem_univ x)
    have hmin : ∀ x, d y.val (r (k y)) ≤ d y.val x := unique p hm ▸ hm
    refine ⟨minimizer_normal S T ht j hj y.val _ hmin,?_⟩
    intro x hx
    exact lt_of_not_ge fun h => hx (unique x fun z => h.trans (hmin z))

open private uniform from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SFramedTube

theorem relative : Specs.IndexGeometry.GEO12.Tube.relative := by
  classical
  intro n m X Y _ _ S T f hf N
  let := SmoothManifolds.AbstractTubularData.normalTopology N
  intro K hK U hU hmaps φ Φ hΦ
  obtain ⟨H,hH⟩ := P202.ThomClass.normalized_tubular_exists hf N
  let F (z : SmoothManifolds.AbstractTubularData.NormalTotal N) :=
    if hz : z ∈ H.domain then (H.homeomorph ⟨z,hz⟩).val else f z.proj
  have eq : ∀ z : H.domain, F z.val = (H.homeomorph z).val :=
    fun z => dite_eq_left z.property
  have hc : JointTopology.TubeContracts.NormalCompatible N H :=
    ⟨F,fun z => (eq z).symm,hH⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (z : K × Euclidean (m-n)) := Φ (z.1.val,z.2)
  have hg : Continuous g := hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let P (z : K × Euclidean (m-n)) := g z ∈ H.domain ∧ F (g z) ∈ U
  have near (p : K) : ∀ᶠ z in 𝓝 (p,(0 : Euclidean (m-n))), P z := by
    have e0 : g (p,0) = SmoothManifolds.AbstractTubularData.normalZero N p.val := by
      simp [g,Φ,SmoothManifolds.AbstractTubularData.normalZero]
    have ho : IsOpen (Subtype.val '' ((fun z : H.domain => (H.homeomorph z).val) ⁻¹' U)) :=
      H.isOpen_domain.isOpenMap_subtype_val _ (hU.preimage
        (continuous_subtype_val.comp H.homeomorph.continuous))
    have mem : g (p,0) ∈ Subtype.val '' ((fun z : H.domain => (H.homeomorph z).val) ⁻¹' U) := by
      rw [e0]
      exact ⟨⟨_,H.zero_mem p.val⟩,show (H.homeomorph ⟨_,H.zero_mem p.val⟩).val ∈ U by
        rw [H.zero_eq]; exact hmaps p.property,rfl⟩
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ho.mem_nhds mem)] with z hz
    obtain ⟨w,hw,ew⟩ := hz
    change w.val = g z at ew
    unfold P
    rw [← ew,eq]
    exact ⟨w.property,hw⟩
  obtain ⟨r,hr,hs⟩ := uniform (P := P) near
  exact ⟨H,F,r/2,hc,eq,half_pos hr,fun p hp v hv =>
    hs (⟨p,hp⟩,v) (hv.trans_lt (half_lt_self hr))⟩

section Scaling
open SmoothManifolds.FrameData JointTopology.STubeShrink
open SmoothManifolds.Frames (trivializationCoordinates_smoothAt smoothAt_from_trivialization)
variable {n k : ℕ} {a : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {S : SmoothManifold n a X} {ι : Type} {E : X → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (g : SmoothFiberMetric B)
local notation "Z" => Bundle.TotalSpace (Euclidean k) E

private theorem metricSquare (x : Z) :
    VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun z : Z => g.form z.proj z.snd z.snd) x := by
  obtain ⟨i,hi⟩ := B.covers x.proj
  let v (z : Z) := (B.trivialization i z).2
  have hs (j : Fin k) : VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun z => v z j) x :=
    (trivializationCoordinates_smoothAt B i x hi).postcomp
      (ContinuousLinearMap.proj (R := ℝ) j).contDiff
  let c (j l : Fin k) (p : X) := g.form p ((B.trivialization i).symm p (Pi.single j 1))
      ((B.trivialization i).symm p (Pi.single l 1))
  have hp := B.projection_smooth x
  have hc (j l) : VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun z : Z => c j l z.proj) x :=
    VectorSmoothAt.comp S.smoothStructure.property.1.1 (f := c j l)
      (g.smooth i j l _ hi) hp
  have h (j) : VectorSmoothAt B.totalManifold.smoothStructure.val
      (fun z : Z => v z j * ∑ l, v z l * c j l z.proj) x := by
    refine ((hs j).prod ?_).postcomp (contDiff_fst.mul contDiff_snd)
    exact VectorSmoothAt.sum (f := fun l z => v z l * c j l z.proj)
      (fun l => ((hs l).prod (hc j l)).postcomp (contDiff_fst.mul contDiff_snd))
  apply (VectorSmoothAt.sum (f := fun j z => v z j * ∑ l, v z l * c j l z.proj) h).congr
  filter_upwards [hp.1.preimage_mem_nhds ((baseOpen B i).mem_nhds hi)] with z hz
  exact (expand g i z.proj hz z.snd z.snd).symm

private def radial (r : X → ℝ) (s : ℝ) (z : Z) : Z :=
  ⟨z.proj,(r z.proj / Real.sqrt (r z.proj ^ 2 + s * g.form z.proj z.snd z.snd)) • z.snd⟩

private theorem radialSmooth (r : X → ℝ) (hr : ScalarSmooth S.smoothStructure.val r)
    (s : ℝ) (x : Z) (hx : 0 < r x.proj ^ 2 + s * g.form x.proj x.snd x.snd) :
    ManifoldSmoothAt B.totalManifold.smoothStructure.val B.totalManifold.smoothStructure.val
      (radial g r s) x := by
  obtain ⟨i,hi⟩ := B.covers x.proj
  have hp := B.projection_smooth x
  have h : VectorSmoothAt B.totalManifold.smoothStructure.val (fun z : Z => r z.proj) x :=
    VectorSmoothAt.comp S.smoothStructure.property.1.1 (f := r)
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hr _)) hp
  have hd := (h.prod (metricSquare g x)).postcomp
    (h := fun t : ℝ × ℝ => t.1 ^ 2 + s * t.2)
    ((contDiff_fst.pow 2).add (contDiff_const.mul contDiff_snd))
  have hf := (h.prod hd).postcompOn (h := fun t : ℝ × ℝ => t.1 / Real.sqrt t.2)
    (s := {t | 0 < t.2}) (isOpen_lt continuous_const continuous_snd) hx
    (contDiffOn_fst.div (contDiffOn_snd.sqrt fun _ h => ne_of_gt h)
      (fun _ h => (Real.sqrt_pos.mpr h).ne'))
  have hv := (hf.prod (trivializationCoordinates_smoothAt B i x hi)).postcomp
    (h := fun z : ℝ × Euclidean k => z.1 • z.2) (contDiff_fst.smul contDiff_snd)
  refine smoothAt_from_trivialization B B.totalManifold.smoothStructure.property.1
    i hi hp hv (fun _ => rfl) ?_
  filter_upwards [hp.1.preimage_mem_nhds ((baseOpen B i).mem_nhds hi)] with z hz
  exact map_smul (B.fiberCoordinates i z.proj hz)
    (r z.proj / Real.sqrt (r z.proj ^ 2 + s * g.form z.proj z.snd z.snd)) z.snd

private theorem radialIdentity (r t s : ℝ) (hr : 0 < r) (h : 0 < r^2 + s*t) :
    let c := r / Real.sqrt (r^2 + s*t)
    0 < r^2 + (-s)*(c*(c*t)) ∧
      r / Real.sqrt (r^2 + (-s)*(c*(c*t))) * c = 1 := by
  let c := r / Real.sqrt (r^2 + s*t)
  have hc : 0 < c := div_pos hr (Real.sqrt_pos.mpr h)
  have hsq : c^2 * (r^2 + s*t) = r^2 := by
    unfold c
    rw [div_pow,Real.sq_sqrt h.le,div_mul_cancel₀ _ h.ne']
  have eq : r^2 + (-s)*(c*(c*t)) = (r*c)^2 := by linarith
  change 0 < r^2 + (-s)*(c*(c*t)) ∧ r / Real.sqrt (r^2 + (-s)*(c*(c*t))) * c = 1
  rw [eq,Real.sqrt_sq (mul_pos hr hc).le]
  exact ⟨sq_pos_of_pos (mul_pos hr hc), by field_simp⟩

private theorem radialCancel (r : X → ℝ) (hr : ∀ p, 0 < r p) (s : ℝ) (x : Z)
    (hx : 0 < r x.proj ^ 2 + s * g.form x.proj x.snd x.snd) :
    let z := radial g r s x
    0 < r z.proj ^ 2 + (-s) * g.form z.proj z.snd z.snd ∧ radial g r (-s) z = x := by
  obtain ⟨hp,he⟩ := radialIdentity _ _ _ (hr x.proj) hx
  let c := r x.proj / Real.sqrt (r x.proj ^ 2 + s * g.form x.proj x.snd x.snd)
  have hform : g.form x.proj (c • x.snd) (c • x.snd) =
      c * (c * g.form x.proj x.snd x.snd) := by
    rw [map_smul,smul_eq_mul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  let u := g.form x.proj (c • x.snd) (c • x.snd)
  change 0 < r x.proj ^ 2 + (-s) * u ∧
    (⟨x.proj,(r x.proj / Real.sqrt (r x.proj ^ 2 + (-s) * u)) • (c • x.snd)⟩ : Z) = x
  unfold u
  rw [hform,smul_smul,he,one_smul]
  exact ⟨hp,rfl⟩

end Scaling

theorem rescale : Specs.IndexGeometry.GEO12.Tube.rescale := by
  intro n k a X _ S ι E _ _ _ B g r hr hp
  let Q := Bundle.TotalSpace (Euclidean k) E
  let t (z : Q) := g.form z.proj z.snd z.snd
  let A := {z : Q | Real.sqrt (t z) < r z.proj}
  have hc : Continuous t := continuous_iff_continuousAt.mpr (fun z => (metricSquare g z).1)
  have hrc : Continuous r := continuous_iff_continuousAt.mpr fun p =>
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hr p)).1
  have ho : IsOpen A := isOpen_lt hc.sqrt (hrc.comp (JointTopology.STubeShrink.projCont B))
  have hpos (z : Q) : 0 < r z.proj ^ 2 + 1 * t z := by
    have hn : 0 ≤ t z := by
      by_cases h : z.snd = 0
      · simp [t,h]
      exact (g.positive _ _ h).le
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (hp _)) (mul_nonneg zero_le_one hn)
  have hneg (z : Q) : z ∈ A ↔ 0 < r z.proj ^ 2 + (-1) * t z := by
    change Real.sqrt (t z) < r z.proj ↔ _
    rw [Real.sqrt_lt' (hp _)]
    rw [neg_one_mul, ← sub_eq_add_neg, sub_pos]
  let f : Q → A := fun z => ⟨radial g r 1 z,
    (hneg _).mpr (radialCancel g r hp 1 z (hpos z)).1⟩
  let b : A → Q := fun z => radial g r (-1) z.val
  let e : Q ≃ A := ⟨f,b,fun z => (radialCancel g r hp 1 z (hpos z)).2,
    fun z => Subtype.ext (by simpa only [neg_neg] using
      (radialCancel g r hp (-1) z.val ((hneg _).mp z.property)).2)⟩
  let L := B.totalManifold.smoothStructure.val
  have hf : ManifoldSmooth L (openSubsetAtlas L A ho) f :=
    smooth_to_openSubset ⊤ L L A ho f (fun z => radialSmooth g r hr 1 z (hpos z))
  have hb : ManifoldSmooth (openSubsetAtlas L A ho) L b := fun z =>
    smoothAt_domRestrict ho (radialSmooth g r hr (-1) z.val ((hneg _).mp z.property))
  let H : Q ≃ₜ A := ⟨e,continuous_iff_continuousAt.mpr (fun x => (hf x).1),
    continuous_iff_continuousAt.mpr (fun x => (hb x).1)⟩
  refine ⟨ho,H,hf,hb,?_⟩
  intro z
  change radial g r 1 z = _
  simp only [radial,one_mul]

namespace Collar
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Specs.Geo06.TubularParametrizations Specs.Geo06.NeatNormalBundle
open private globalize_normalized_tube from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatTubularNeighborhood

variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (C : SmoothCollar S) (B : SmoothCollar T) (N : NormalBundle S T Subtype.val)
local notation "Z" => NormalTotal N
attribute [local instance] normalTopology

/-- Product coordinates are only needed for germs along the zero section.
No global injectivity is required here. -/
structure ProductGerm where
  f : Z → Y
  O : Set Z
  ho : IsOpen O
  hz : ∀ p : s, (⟨p,0⟩ : Z) ∈ O
  zero : ∀ p : s, f ⟨p,0⟩ = p.val
  vertical : ∀ p : s, ∀ v : NormalFiber N p, ∃ w,
    CurveRepresentsDerivation T p.val .twoSided (fun t => f ⟨p,t • v⟩) w ∧
    normalProjection N p w = v
  smooth : ManifoldSmoothOn (Specs.Geo06.TubularParametrizations.normalBundle N).totalManifold.smoothStructure.val
    T.smoothStructure.val f O
  inverse : ∀ x ∈ O, ∃ e : OpenPartialHomeomorph Z Y, x ∈ e.source ∧ EqOn e f e.source ∧
    ManifoldSmoothOn T.smoothStructure.val
      (Specs.Geo06.TubularParametrizations.normalBundle N).totalManifold.smoothStructure.val
      e.symm e.target
  g : SmoothFiberMetric (Specs.Geo06.TubularParametrizations.normalBundle N)
  width : ℝ
  positive : 0 < width
  product : ∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < width →
    ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val,
      ∀ v, g.form _ (L v) (L v) = g.form _ v v ∧
        (⟨p.val,v⟩ ∈ O → ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ O →
          ∃ hy : f ⟨p.val,v⟩ ∈ intrinsicBoundary T,
            f ⟨(C.toHomeomorph (p,t)).val,L v⟩ = (B.toHomeomorph (⟨_,hy⟩,t)).val)

def HasProductTube : Prop :=
  ∃ (τ : NormalizedTube N) (δ : ℝ), 0 < δ ∧
    ∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < δ →
      ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val,
      ∀ v, (⟨p.val,v⟩ ∈ τ.tube.source ↔
        ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ τ.tube.source) ∧
        (⟨p.val,v⟩ ∈ τ.tube.source →
          ∃ hy : τ.tube.map ⟨p.val,v⟩ ∈ intrinsicBoundary T,
            τ.tube.map ⟨(C.toHomeomorph (p,t)).val,L v⟩ =
              (B.toHomeomorph (⟨_,hy⟩,t)).val)

private theorem locallyClosed (T : SmoothManifold m b Y) [CompactSpace s] : IsLocallyClosed s := by
  let := T.topologicalManifold.hausdorff
  exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed.isLocallyClosed

theorem globalize [CompactSpace s] (G : ProductGerm C B N) : HasProductTube C B N := by
  obtain ⟨V,hV,hvo,hz,glue⟩ := globalize_normalized_tube N (locallyClosed T)
    G.f G.O G.ho G.hz G.zero G.vertical G.smooth G.inverse
  obtain ⟨r,hr,hp,_,_,hrv⟩ :=
    Geo06.BundleDiscShrinking.exists_smooth_disc_neighborhood G.g V hV hz
  obtain ⟨c,hc,hcr⟩ := lowerBound r (continuous_iff_continuousAt.mpr fun x =>
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hr x)).1) hp
  let D := {z : Z | Real.sqrt (G.g.form z.proj z.snd z.snd) < c}
  have hD : IsOpen D := isOpen_lt (JointTopology.STubeShrink.normCont G.g).sqrt continuous_const
  have hdv : D ⊆ V := fun z h => hrv (lt_trans h (hcr z.proj))
  obtain ⟨τ,hτ,_,he⟩ := glue D hD hdv (by intro p; simpa [D] using hc)
  refine ⟨τ,G.width,G.positive,?_⟩
  intro p t ht
  obtain ⟨L,hL⟩ := G.product p t ht
  refine ⟨L,fun v => ?_⟩
  rw [hτ,he]
  have hequiv : (⟨p.val,v⟩ : Z) ∈ D ↔ (⟨(C.toHomeomorph (p,t)).val,L v⟩ : Z) ∈ D := by
    simp only [D,Set.mem_ofPred_eq,(hL v).1]
  exact ⟨hequiv,fun hv => (hL v).2 (hvo (hdv hv)) (hvo (hdv (hequiv.mp hv)))⟩

theorem emptyBoundary [CompactSpace s]
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (hi : IsSmoothEmbedding S T Subtype.val) (he : intrinsicBoundary S = ∅) :
    HasProductTube C B N := by
  obtain ⟨BS⟩ := Geo06.NeatNormalBundle.exists_induced_boundary S
  obtain ⟨BT⟩ := Geo06.NeatNormalBundle.exists_induced_boundary T
  have vac (p : intrinsicBoundary S) : False := by simpa [he] using p.property
  obtain ⟨_,_,_,_,⟨τ,_⟩,_⟩ := neat S T BS BT h (locallyClosed T)
    ((Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned S T Subtype.val).mpr hi)
    N (fun p => (vac p).elim)
  exact ⟨τ,1,one_pos,fun p => (vac p).elim⟩

section Matching
open private collarChart collarChart_mem collarChart_source collarChart_apply collarMap collarMap_openEmbedding
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks

open private boundary_differential_injective dimension_pos_of_boundary
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle

section Height
variable {k : ℕ} {d : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {R : SmoothManifold k d X} (A : SmoothCollar R)

/-- The height is used only in the open image of the collar. -/
def height (x : X) : ℝ := by
  classical
  exact if hx : x ∈ A.neighborhood then (A.toHomeomorph.symm ⟨x,hx⟩).2.val else 0

theorem height_apply (q : intrinsicBoundary R) (t : CollarTime) :
    height A (A.toHomeomorph (q,t)).val = t.val := by
  simp only [height,dite_eq_left (A.toHomeomorph (q,t)).property,
    Subtype.coe_eta,Homeomorph.symm_apply_apply]

theorem height_zero (q : intrinsicBoundary R) : height A q.val = 0 := by
  rw [← A.zero_section q,height_apply]; rfl

/-- In a chart adapted to the given collar, its height is the last coordinate.
In particular its differential is nonzero even at an endpoint. -/
theorem height_germ (q : intrinsicBoundary R) :
    ∃ u : SmoothGerm R q.val, Germ.ofFun (height A) = u.val ∧
      ∃ v : SmoothManifolds.TangentData.TangentSpace R q.val, v.val u = 1 := by
  cases k with
  | zero =>
    have := dimension_pos_of_boundary R q
    exact (lt_irrefl _ this).elim
  | succ k =>
    cases d with
    | euclidean => exact False.elim (by
        have h := q.property
        exact (show intrinsicBoundary R ⊆ ∅ by rw [Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean R]) h)
    | halfSpace =>
      let : Nonempty (ModelSpace (k+1) .halfSpace) := ⟨⟨0,by simp [modelSet,halfSpaceSet]⟩⟩
      obtain ⟨e, he, hq⟩ := R.smoothStructure.property.1.1 q.val
      obtain ⟨_,_,hf⟩ := SmoothManifolds.exists_boundary_smoothManifold R
      obtain ⟨b,_,hb⟩ := hf e he ⟨⟨q,hq⟩⟩
      let c := collarChart A b
      have hc := collarChart_mem A he hb
      have hs : q.val ∈ c.source := by
        rw [← A.zero_section q]
        exact (collarChart_source A hb (q,timeZero)).mpr hq
      refine ⟨SmoothManifolds.coordinateGerm R q.val c hc hs (Fin.last k),?_,?_⟩
      · apply (Germ.coe_eq (f := height A) (g := fun y => (c y).val (Fin.last k)) (l := 𝓝 q.val)).mpr
        have hm : Filter.map (collarMap A) (𝓝 (q,timeZero)) = 𝓝 q.val :=
          ((collarMap_openEmbedding A).map_nhds_eq (q,timeZero)).trans
            (congrArg nhds (A.zero_section q))
        rw [← hm]
        apply eventually_map.mpr
        have ho : IsOpen {z : CollarSource R | z.1.val ∈ e.source} :=
          e.open_source.preimage (continuous_subtype_val.comp continuous_fst)
        filter_upwards [ho.mem_nhds (show (q,timeZero) ∈ _ from hq)] with z hz
        change height A (A.toHomeomorph (z.1,z.2)).val =
          (collarChart A b (collarMap A z)).val (Fin.last k)
        rw [height_apply,collarChart_apply A hb z hz]
        simp [collarCoordinates]
      · obtain ⟨v,hv⟩ := (SmoothManifolds.coordinateDerivationMap_bijective R q.val c hc hs).2
          (fun _ => 1)
        exact ⟨v,congrFun hv (Fin.last k)⟩
end Height

variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (C : SmoothCollar S) (B : SmoothCollar T) (N : NormalBundle S T Subtype.val)
    (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (matchC : ∀ p t, (C.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (boundaryInclusion h p,t)).val)

include matchC in
theorem heights_agree (p : intrinsicBoundary S) :
    height B ∘ (Subtype.val : s → Y) =ᶠ[𝓝 p.val] height C := by
  filter_upwards [C.isOpen_neighborhood.mem_nhds (C.boundary_subset p.property)] with x hx
  obtain ⟨⟨q,t⟩,eq⟩ := C.toHomeomorph.surjective ⟨x,hx⟩
  have hx' : (C.toHomeomorph (q,t)).val = x := congrArg Subtype.val eq
  rw [← hx',Function.comp_apply,matchC,height_apply,height_apply]

private theorem hyperplane {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P Q : Submodule ℝ V) (h : Q < P ⊔ Q) (hQ : Module.finrank ℝ Q = Module.finrank ℝ V - 1) :
    P ⊔ Q = ⊤ := by
  by_contra hn
  have hlt := Submodule.finrank_lt_finrank_of_lt h
  have hupp := Submodule.finrank_lt hn
  omega

private theorem transverse_of_height {U V W : Type}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (f : U →ₗ[ℝ] W) (j : V →ₗ[ℝ] W) (hj : Function.Injective j)
    (hd : Module.Finite ℝ W ∧ Module.finrank ℝ W = m)
    (hv : Module.finrank ℝ V = m - 1)
    (test : W → ℝ) (v : U) (h1 : test (f v) = 1) (h0 : ∀ x, test (j x) = 0) :
    f.range ⊔ j.range = ⊤ := by
  let := Module.addCommMonoidToAddCommGroup ℝ (M := W)
  let := Module.addCommMonoidToAddCommGroup ℝ (M := V)
  let := hd.1
  apply hyperplane
  · refine lt_of_le_not_ge le_sup_right ?_
    intro he
    obtain ⟨x,hx⟩ := he (Submodule.mem_sup_left (show f v ∈ f.range from ⟨v,rfl⟩))
    exact one_ne_zero (h1.symm.trans ((congrArg test hx.symm).trans (h0 x)))
  · rw [LinearMap.finrank_range_of_inj hj,hd.2,hv]

private theorem boundary_vanish (BT : InducedBoundary T) (q : intrinsicBoundary T)
    (u : SmoothGerm T q.val) (hu : Germ.ofFun (height B) = u.val)
    (x : SmoothManifolds.TangentData.TangentSpace BT.manifold q) :
    (Specs.Geo06.TangentDifferential.differentialValue BT.manifold T Subtype.val BT.smooth q x).val u = 0 := by
  have hz : Germ.ofFun (height B ∘ (Subtype.val : intrinsicBoundary T → Y)) =
      (0 : SmoothGerm BT.manifold q).val :=
    (Germ.coe_eq (g := fun _ => (0 : ℝ))).mpr (Eventually.of_forall (height_zero B))
  exact (Geo06.TangentDifferential.differential_spec BT.manifold T Subtype.val BT.smooth q
    x u 0 (height B) hu hz).trans (map_zero _)

private theorem span_at_point {U V : Type}
    [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
    (x : Y)
    (f : U →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace T x)
    (j : V →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace T x)
    (hj : Function.Injective j) (hd : Module.finrank ℝ V = m - 1)
    (u : SmoothGerm T x) (v : U) (hv : (f v).val u = 1) (h0 : ∀ y, (j y).val u = 0) :
    f.range ⊔ j.range = ⊤ :=
  transverse_of_height f j hj (Geo06.TangentDerivations.tangent_dimension T x)
    hd (fun w => w.val u) v hv h0

include matchC in
theorem transverse (BT : InducedBoundary T) : IsTransverseAlongBoundary BT h N := by
  intro p
  let q := boundaryInclusion h p
  obtain ⟨u,hu,_⟩ := height_germ B q
  obtain ⟨w,hw,v,hv⟩ := height_germ C p
  have diff : (N.differential p.val v).val u = 1 :=
    (N.isDifferential p.val v u w (height B) hu
      ((Germ.coe_eq.mpr (heights_agree C B h matchC p)).trans hw)).trans hv
  exact span_at_point (T := T) p.val.val (N.differential p.val)
    (ambientBoundaryDifferential BT h p) (boundary_differential_injective T BT q)
    (Geo06.TangentDerivations.tangent_dimension BT.manifold q).2
    u v diff (boundary_vanish B BT q u hu)

open private exists_ambient_neat_tubes from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatTubularNeighborhood

attribute [local instance] normalTopology

include matchC in
theorem boundaryTube [CompactSpace s] (hi : IsSmoothEmbedding S T Subtype.val) :
    ∃ τ : NormalizedTube N, ∀ z ∈ τ.tube.source,
      τ.tube.map z ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S := by
  obtain ⟨BS⟩ := Geo06.NeatNormalBundle.exists_induced_boundary S
  obtain ⟨BT⟩ := Geo06.NeatNormalBundle.exists_induced_boundary T
  have hc : IsLocallyClosed s := by
    let := T.topologicalManifold.hausdorff
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed.isLocallyClosed
  have hi' := (Geo06.ManifoldMapClasses.smoothEmbedding_iff_pinned S T Subtype.val).mpr hi
  obtain ⟨_,hj⟩ := Geo06.NeatNormalBundle.neat_normal S T BS BT h hc hi' N
    (transverse C B N h matchC BT)
  obtain ⟨V,hV,hz,hglue⟩ := exists_ambient_neat_tubes N BT h hi.1 hc hj
  obtain ⟨τ,_,hb⟩ := hglue V hV Subset.rfl hz
  exact ⟨τ,hb⟩

include matchC in
theorem zeroRank [CompactSpace s] (hi : IsSmoothEmbedding S T Subtype.val) (hm : m ≤ n) :
    HasProductTube C B N := by
  obtain ⟨τ,_⟩ := boundaryTube C B N h matchC hi
  have : IsEmpty (Fin (m-n)) := by rw [Nat.sub_eq_zero_of_le hm]; infer_instance
  have (p : s) : Subsingleton (NormalFiber N p) := by
    obtain ⟨i,hi⟩ := (Specs.Geo06.TubularParametrizations.normalBundle N).covers p
    exact ((Specs.Geo06.TubularParametrizations.normalBundle N).fiberCoordinates i p hi).injective.subsingleton
  refine ⟨τ,1,one_pos,?_⟩
  intro p t _
  let L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val :=
    LinearEquiv.ofSubsingleton (R := ℝ) _ _
  refine ⟨L,fun v => ?_⟩
  rw [Subsingleton.elim v 0,Subsingleton.elim (L 0) 0]
  refine ⟨iff_of_true (τ.tube.zero_mem _) (τ.tube.zero_mem _),fun _ => ?_⟩
  rw [τ.tube.zero_eq,τ.tube.zero_eq]
  exact ⟨(boundaryInclusion h p).property, matchC p t⟩

end Matching
end Collar
end IndexGeometry.GEO12.Support.Tube

namespace IndexGeometry.GEO12.Support.Tube.Collar
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Specs.Geo06.TubularParametrizations Specs.Geo06.NeatNormalBundle
open SmoothManifolds.FiniteRegularityData SmoothManifolds.BundleData
open SmoothManifolds (coordinateDerivationEquiv coordinateGerm)
open private fiberRay_smoothAt_zero from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularParametrizations
open private bundle_boundary local_inverse_on_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatTubularNeighborhood

variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}

private theorem curve_in_range {k : ℕ} {d : SmoothManifolds.ModelKind}
    {X : Type} [TopologicalSpace X] (R : SmoothManifold k d X)
    (f : X → Y) (x : X) (y : Y) (hy : f x = y)
    (c : ModelChart k d X) (hc : c ∈ R.smoothStructure.val) (hx : x ∈ c.source)
    (e : ModelChart m b Y) (he : e ∈ T.smoothStructure.val) (hey : y ∈ e.source)
    (hf : ManifoldSmoothAt R.smoothStructure.val T.smoothStructure.val f x)
    (γ : ℝ → X) (hγ : CurveSmoothAt R x .twoSided γ)
    (w : SmoothManifolds.TangentData.TangentSpace T y)
    (hw : CurveRepresentsDerivation T y .twoSided (f ∘ γ) w) :
    ∃ v, chartDerivative c e f x v = coordinateDerivationEquiv T y e he hey w := by
  obtain ⟨v,hv⟩ := SmoothManifolds.curve_chart_hasDeriv R x .twoSided γ hγ c hc hx
  obtain ⟨G,hG,eq⟩ := SmoothManifolds.FiniteRegularity.chartDerivative_exists ⊤ le_top
    c e f x (hf.2 c hc e he hx (hy.symm ▸ hey))
  have ht := hγ.2.1.tendsto
  change Tendsto γ (𝓝[univ] 0) (𝓝 (γ 0)) at ht
  rw [nhdsWithin_univ,hγ.1] at ht
  have hG' : HasFDerivAt G (chartDerivative c e f x) (c (γ 0)).val := hγ.1.symm ▸ hG
  have hv' : HasDerivAt (fun t => (c (γ t)).val) v 0 := hasDerivWithinAt_univ.mp hv
  have hg : HasDerivAt (fun t => (e (f (γ t))).val) (chartDerivative c e f x v) 0 :=
    (hG'.comp_hasDerivAt 0 hv').congr_of_eventuallyEq (eq.comp_tendsto ht).symm
  exact ⟨v,(funext (SmoothManifolds.curve_coordinate_values T y e he hey .twoSided
    _ w hw _ hg.hasDerivWithinAt)).symm⟩

private theorem span_quotient {U V W : Type} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (i : U →ₗ[ℝ] V) (D : W →ₗ[ℝ] V)
    (hi : ∀ u, ∃ z, D z = i u)
    (hv : letI := Module.addCommMonoidToAddCommGroup ℝ (M := V); ∀ v : V ⧸ i.range, ∃ w, i.range.mkQ w = v ∧ ∃ z, D z = w) :
    Function.Surjective D := by
  let := Module.addCommMonoidToAddCommGroup ℝ (M := V)
  intro y
  obtain ⟨w,hw,z,rfl⟩ := hv (i.range.mkQ y)
  have h : y - D z ∈ i.range := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hw, sub_self]
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := hi u
  exact ⟨v+z,by rw [map_add,hv,hu,sub_add_cancel]⟩

variable (N : NormalBundle S T Subtype.val)
local notation "Z" => NormalTotal N
local notation "A" => Specs.Geo06.TubularParametrizations.normalBundle N
attribute [local instance] normalTopology

private theorem chartBijective (hnm : n ≤ m) (hi : IsSmoothMap S T Subtype.val)
    (F : Z → Y) (hzero : ∀ p : s, F ⟨p,0⟩ = p.val)
    (hvert : ∀ p : s, ∀ v : NormalFiber N p, ∃ w,
      CurveRepresentsDerivation T p.val .twoSided (fun t => F ⟨p,t • v⟩) w ∧
      normalProjection N p w = v)
    (p : s) (hf : ManifoldSmoothAt (A).totalManifold.smoothStructure.val T.smoothStructure.val F ⟨p,0⟩)
    (c : ModelChart (n+(m-n)) (SmoothManifolds.ProductData.productKind n a (m-n) .euclidean) Z) (hc : c ∈ (A).totalManifold.smoothStructure.val)
    (hx : (⟨p,0⟩ : Z) ∈ c.source)
    (e : ModelChart m b Y) (he : e ∈ T.smoothStructure.val) (hey : p.val ∈ e.source) :
    Function.Bijective (chartDerivative c e F ⟨p,0⟩) := by
  obtain ⟨d,hd,hp⟩ := S.smoothStructure.property.1.1 p
  let D := chartDerivative c e F ⟨p,0⟩
  let E := coordinateDerivationEquiv T p.val e he hey
  let J := coordinateDerivationEquiv S p d hd hp
  have surj : Function.Surjective (E.symm.toLinearMap.comp D.toLinearMap) := by
    apply span_quotient (N.differential p)
    · intro u
      let z : s → Z := fun x => ⟨x,0⟩
      have hz := (A).zero_smooth p
      have comp := SmoothManifolds.FiniteRegularity.chartDerivative_comp ⊤ le_top
        d c e z F p hp hz.1 (hz.2 d hd c hc hp hx) (hf.2 c hc e he hx ((hzero p).symm ▸ hey))
      rw [show F ∘ z = (Subtype.val : s → Y) from funext hzero] at comp
      have coord := SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative
        S T Subtype.val hi p (N.differential p) (N.isDifferential p) d e hd he hp hey J E
        ⟨coordinateGerm S p d hd hp,fun _ => rfl,fun _ _ => rfl⟩
        ⟨coordinateGerm T p.val e he hey,fun _ => rfl,fun _ _ => rfl⟩ u
      rw [comp] at coord
      exact ⟨chartDerivative d c z p (J u),E.symm_apply_eq.mpr coord.symm⟩
    · intro v
      obtain ⟨w,hw,hq⟩ := hvert p v
      obtain ⟨z,hz⟩ := curve_in_range (A).totalManifold F ⟨p,0⟩ p.val (hzero p)
        c hc hx e he hey hf _ (fiberRay_smoothAt_zero A p v) w hw
      exact ⟨w,hq,z,E.symm_apply_eq.mpr hz⟩
  have hs : Function.Surjective D.toLinearMap := by
    intro y
    obtain ⟨z,hz⟩ := surj (E.symm y)
    exact ⟨z,E.symm.injective hz⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Euclidean,Nat.add_sub_of_le hnm])).mpr hs,hs⟩

open SmoothManifolds.BundleMetricData
variable (C : SmoothCollar S) (B : SmoothCollar T)

/-- A normalized smooth product near zero needs only the boundary condition
to obtain the inverse charts in the globalization argument. -/
theorem ofBoundaryProduct [CompactSpace s] (hnm : n ≤ m) (hi : IsSmoothMap S T Subtype.val)
    (f : Z → Y) (O : Set Z) (ho : IsOpen O)
    (hz : ∀ p : s, (⟨p,0⟩ : Z) ∈ O) (zero : ∀ p : s, f ⟨p,0⟩ = p.val)
    (vertical : ∀ p : s, ∀ v : NormalFiber N p, ∃ w,
      CurveRepresentsDerivation T p.val .twoSided (fun t => f ⟨p,t • v⟩) w ∧
      normalProjection N p w = v)
    (smooth : ManifoldSmoothOn (A).totalManifold.smoothStructure.val T.smoothStructure.val f O)
    (boundary : ∀ z ∈ O, f z ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S)
    (g : SmoothFiberMetric A) (width : ℝ) (positive : 0 < width)
    (product : ∀ p : intrinsicBoundary S, ∀ t : CollarTime, t.val < width →
      ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (C.toHomeomorph (p,t)).val,
        ∀ v, g.form (C.toHomeomorph (p,t)).val (L v) (L v) = g.form p.val v v ∧
          (⟨p.val,v⟩ ∈ O → ⟨(C.toHomeomorph (p,t)).val,L v⟩ ∈ O →
            ∃ hy : f ⟨p.val,v⟩ ∈ intrinsicBoundary T,
              f ⟨(C.toHomeomorph (p,t)).val,L v⟩ = (B.toHomeomorph (⟨_,hy⟩,t)).val)) :
    HasProductTube C B N := by
  let R := (A).totalManifold
  have hb : ∀ x ∈ O, f x ∈ intrinsicBoundary T ↔ x ∈ intrinsicBoundary R :=
    fun x hx => (boundary x hx).trans (bundle_boundary A x).symm
  obtain ⟨U,hU,hzU,hUO,hs,hl⟩ := SmoothManifolds.TubularLocalGeometry.local_inverse_locus
    _ _ f O (Set.range (fun p : s => (⟨p,0⟩ : Z))) smooth (by
      rintro _ ⟨p,rfl⟩
      obtain ⟨c,hc,hx⟩ := R.smoothStructure.property.1.1 (⟨p,0⟩ : Z)
      obtain ⟨e,he,hey⟩ := T.smoothStructure.property.1.1 p.val
      exact local_inverse_on_open R T O ho f smooth hb _ (hz p) c e hc he hx
        ((zero p).symm ▸ hey)
        (chartBijective N hnm hi f zero vertical p (smooth _ (hz p)) c hc hx e he hey))
  refine globalize C B N ⟨f,U,hU,fun p => hzU ⟨p,rfl⟩,zero,vertical,hs,?_,g,width,positive,?_⟩
  · intro x hx
    obtain ⟨e,he,_,eq,inv⟩ := hl x hx
    exact ⟨e,he,eq,inv⟩
  · intro p t ht
    obtain ⟨L,hL⟩ := product p t ht
    exact ⟨L,fun v => ⟨(hL v).1,fun a b => (hL v).2 (hUO a) (hUO b)⟩⟩
end IndexGeometry.GEO12.Support.Tube.Collar

open SmoothManifolds.BoundaryData SmoothManifolds.CollarData
open Set Filter
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.Support.Tube.Collar
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open private blend blend_contDiff blend_bounds
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CollarIsotopyTracks
variable {k : ℕ} {d : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {R : SmoothManifold k d X} (C : SmoothCollar R)

/-- Time collapses on the first third and is unchanged on the last third. -/
def compressTime (t : CollarTime) : CollarTime :=
  ⟨t.val * blend t.val, mul_nonneg t.property.1 (blend_bounds _).1,
    lt_of_le_of_lt (mul_le_of_le_one_right t.property.1 (blend_bounds _).2) t.property.2⟩

theorem compressTime_le (t : CollarTime) : (compressTime t).val ≤ t.val :=
  mul_le_of_le_one_right t.property.1 (blend_bounds _).2

theorem compressTime_zero (t : CollarTime) (h : t.val ≤ 1/3) :
    compressTime t = timeZero := by
  apply Subtype.ext
  change t.val * Real.smoothTransition (3*t.val-1) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem compressTime_id (t : CollarTime) (h : 2/3 ≤ t.val) :
    compressTime t = t := by
  apply Subtype.ext
  change t.val * Real.smoothTransition (3*t.val-1) = t.val
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

def compress (x : X) : X := by
  classical
  exact if hx : x ∈ C.neighborhood then
    let z := C.toHomeomorph.symm ⟨x,hx⟩
    (C.toHomeomorph (z.1,compressTime z.2)).val
  else x

theorem compress_apply (p : intrinsicBoundary R) (t : CollarTime) :
    compress C (C.toHomeomorph (p,t)).val = (C.toHomeomorph (p,compressTime t)).val := by
  simp only [compress,dite_eq_left (C.toHomeomorph (p,t)).property,Subtype.coe_eta,
    Homeomorph.symm_apply_apply]

private def compressCoord (n : ℕ) (v : Euclidean (n+1)) : Euclidean (n+1) :=
  Fin.snoc (fun i => v i.castSucc) (v (Fin.last n) * blend (v (Fin.last n)))

private theorem compressCoord_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (compressCoord n) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [compressCoord,Fin.snoc_last]
    exact (contDiff_apply ℝ _ _).mul (blend_contDiff.comp (contDiff_apply ℝ _ _))
  · simp only [compressCoord,Fin.snoc_castSucc]
    exact contDiff_apply ℝ _ _

theorem compress_smoothAt {x : X} (hx : x ∈ C.neighborhood) :
    ManifoldSmoothAt R.smoothStructure.val R.smoothStructure.val (compress C) x := by
  let z : C.neighborhood := ⟨x,hx⟩
  let f : C.neighborhood → CollarSource R := fun w =>
    ((C.toHomeomorph.symm w).1,compressTime (C.toHomeomorph.symm w).2)
  have ht : Continuous compressTime :=
    (continuous_subtype_val.mul (blend_contDiff.continuous.comp continuous_subtype_val)).subtype_mk _
  have hf : Continuous f := (C.toHomeomorph.symm.continuous.fst).prodMk
    (ht.comp C.toHomeomorph.symm.continuous.snd)
  have eq (w : C.neighborhood) : compress C w.val = (C.toHomeomorph (f w)).val := by
    simp only [compress,dite_eq_left w.property,Subtype.coe_eta,f]
  have hj := C.isOpen_neighborhood.isOpenEmbedding_subtypeVal
  constructor
  · change ContinuousAt (compress C) z.val
    apply hj.continuousAt_iff.mp
    rw [show compress C ∘ Subtype.val = (fun w : C.neighborhood => (C.toHomeomorph (f w)).val)
      from funext eq]
    exact (continuous_subtype_val.comp (C.toHomeomorph.continuous.comp hf)).continuousAt
  intro e he a ha hx' hy
  obtain ⟨b,hb,hq⟩ := R.smoothStructure.property.1.1 (C.toHomeomorph.symm z).1.val
  have update : LocalCoordinateExtension (⊤ : ℕ∞) (collarCoordinates b ∘ C.toHomeomorph.symm)
      (collarCoordinates b ∘ f) z := by
    refine ⟨univ,isOpen_univ,mem_univ _,compressCoord (k-1),
      (compressCoord_smooth _).contDiffOn,?_⟩
    apply Eventually.of_forall
    intro w
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [compressCoord,collarCoordinates,f,compressTime]
  have hy' : (C.toHomeomorph (f z)).val ∈ a.source := by rw [← eq]; exact hy
  obtain ⟨U,hU,hz,G,hG,hEq⟩ := ((SmoothManifolds.LocalCoordinateExtension.precomp
    (C.smooth_forward b a hb ha (f z) hq hy') hf.continuousAt rfl).comp update).comp
    (C.smooth_inverse e b he hb z hx' hq)
  refine ⟨U,hU,hz,G,hG,?_⟩
  change _ =ᶠ[𝓝 z.val] _
  rw [← hj.map_nhds_eq z]
  apply eventually_map.mpr
  filter_upwards [hEq] with w hw
  rw [eq]
  exact hw

def strip (r : ℝ) : Set X :=
  (fun w : CollarSource R => (C.toHomeomorph w).val) '' {w | w.2.val ≤ r}

theorem strip_compact [CompactSpace X] {r : ℝ} (hr : r < 1) :
    IsCompact (strip C r) := by
  have : CompactSpace (intrinsicBoundary R) := isCompact_iff_compactSpace.mp
    (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary R).isCompact
  let f : intrinsicBoundary R × Icc (0 : ℝ) r → CollarSource R :=
    fun w => (w.1,⟨w.2.val,w.2.property.1,lt_of_le_of_lt w.2.property.2 hr⟩)
  have hf : Continuous f := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have he : {w : CollarSource R | w.2.val ≤ r} = range f := by
    ext w
    exact ⟨fun h => ⟨(w.1,⟨w.2.val,w.2.property.1,h⟩),rfl⟩,
      by rintro ⟨v,rfl⟩; exact v.2.property.2⟩
  unfold strip
  rw [he]
  exact (isCompact_range hf).image (continuous_subtype_val.comp C.toHomeomorph.continuous)

theorem compress_outside {x : X} (hx : x ∉ strip C (2/3)) : compress C x = x := by
  by_cases h : x ∈ C.neighborhood
  · obtain ⟨⟨p,t⟩,he⟩ := C.toHomeomorph.surjective ⟨x,h⟩
    have ht : 2/3 ≤ t.val := le_of_not_ge (fun ht => hx ⟨(p,t),ht,congrArg Subtype.val he⟩)
    calc
      _ = compress C (C.toHomeomorph (p,t)).val := congrArg _ (congrArg Subtype.val he).symm
      _ = x := by rw [compress_apply,compressTime_id t ht,he]
  · simp [compress,h]

theorem compress_smooth [CompactSpace X] : IsSmoothMap R R (compress C) := by
  intro x
  by_cases hx : x ∈ C.neighborhood
  · exact compress_smoothAt C hx
  let := R.topologicalManifold.hausdorff
  have h : x ∉ strip C (2/3) := by
    rintro ⟨w,_,rfl⟩
    exact hx (C.toHomeomorph w).property
  apply SmoothManifolds.manifoldContDiffAt_congr
    (SmoothManifolds.manifoldContDiff_id ⊤ _ R.smoothStructure.property.1 x)
  filter_upwards [(strip_compact C (r := 2/3) (by norm_num)).isClosed.isOpen_compl.mem_nhds h]
    with y hy
  exact (compress_outside C hy).symm

def delay (x : X) := height C x - height C (compress C x)

theorem delay_apply (q : intrinsicBoundary R) (t : CollarTime) :
    delay C (C.toHomeomorph (q,t)).val = t.val - (compressTime t).val := by
  rw [delay,compress_apply,height_apply,height_apply]

theorem delay_nonneg (x : X) : 0 ≤ delay C x := by
  by_cases hx : x ∈ C.neighborhood
  · obtain ⟨⟨q,t⟩,he⟩ := C.toHomeomorph.surjective ⟨x,hx⟩
    rw [← show (C.toHomeomorph (q,t)).val = x from congrArg Subtype.val he,delay_apply]
    exact sub_nonneg.mpr (compressTime_le t)
  · simp [delay,compress,hx]

theorem delay_eq_zero_iff (x : X) : delay C x = 0 ↔ compress C x = x := by
  by_cases hx : x ∈ C.neighborhood
  · obtain ⟨⟨q,t⟩,he⟩ := C.toHomeomorph.surjective ⟨x,hx⟩
    rw [← show (C.toHomeomorph (q,t)).val = x from congrArg Subtype.val he,delay_apply,
      sub_eq_zero,compress_apply]
    constructor
    · intro h
      rw [show compressTime t = t from Subtype.ext h.symm]
    · intro h
      exact congrArg (fun w : CollarSource R => w.2.val)
        (C.toHomeomorph.injective (Subtype.ext h)).symm
  · simp [delay,compress,hx]

theorem compress_boundary (q : intrinsicBoundary R) : compress C q.val = q.val := by
  rw [← C.zero_section q,compress_apply,compressTime_zero timeZero (by change (0:ℝ) ≤ 1/3; norm_num)]

/-- Advance by u where the translated time is defined. -/
def advance (u : ℝ) (x : X) : X := by
  classical
  exact if hx : x ∈ C.neighborhood then
    let z := C.toHomeomorph.symm ⟨x,hx⟩
    if ht : z.2.val + u ∈ Ico (0:ℝ) 1 then
      (C.toHomeomorph (z.1,⟨_,ht⟩)).val else x
  else x

theorem advance_apply (q : intrinsicBoundary R) (t : CollarTime) (u : ℝ)
    (h : t.val + u ∈ Ico (0:ℝ) 1) :
    advance C u (C.toHomeomorph (q,t)).val = (C.toHomeomorph (q,⟨_,h⟩)).val := by
  simp only [advance,dite_eq_left (C.toHomeomorph (q,t)).property,Subtype.coe_eta,
    Homeomorph.symm_apply_apply,dite_eq_left h]

theorem advance_zero (x : X) : advance C 0 x = x := by
  by_cases hx : x ∈ C.neighborhood
  · obtain ⟨⟨q,t⟩,he⟩ := C.toHomeomorph.surjective ⟨x,hx⟩
    rw [← show (C.toHomeomorph (q,t)).val = x from congrArg Subtype.val he,
      advance_apply C q t 0 (by simp)]
    simp
  · simp [advance,hx]

theorem advance_boundary (q : intrinsicBoundary R) (t : CollarTime) :
    advance C t.val q.val = (C.toHomeomorph (q,t)).val := by
  rw [← C.zero_section q,advance_apply C q timeZero _ (by simp [timeZero])]
  simp [timeZero]

theorem collar_boundary_iff (q : intrinsicBoundary R) (t : CollarTime) :
    (C.toHomeomorph (q,t)).val ∈ intrinsicBoundary R ↔ t.val = 0 := by
  constructor
  · intro h
    exact (height_apply C q t).symm.trans (height_zero C ⟨_,h⟩)
  · intro h
    rw [show t = timeZero from Subtype.ext h,C.zero_section]
    exact q.property

theorem advance_boundary_iff (x : X) (hx : x ∈ C.neighborhood)
    (u : ℝ) (hu : 0 ≤ u) (ht : height C x + u < 1) :
    advance C u x ∈ intrinsicBoundary R ↔ x ∈ intrinsicBoundary R ∧ u = 0 := by
  obtain ⟨⟨q,t⟩,he⟩ := C.toHomeomorph.surjective ⟨x,hx⟩
  rw [← show (C.toHomeomorph (q,t)).val = x from congrArg Subtype.val he] at ht ⊢
  rw [height_apply] at ht
  rw [advance_apply C q t u ⟨add_nonneg t.property.1 hu,ht⟩,collar_boundary_iff,
    collar_boundary_iff]
  exact add_eq_zero_iff_of_nonneg t.property.1 hu

section Pair
variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (D : SmoothCollar S) (B : SmoothCollar T)
open Specs.Geo06.NeatNormalBundle
variable (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (matchC : ∀ p t, (D.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (boundaryInclusion h p,t)).val)

include matchC in
theorem restore (x : s) : advance B (delay D x) (compress D x).val = x.val := by
  by_cases hx : x ∈ D.neighborhood
  · obtain ⟨⟨q,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
    rw [← show (D.toHomeomorph (q,t)).val = x from congrArg Subtype.val he,
      delay_apply,compress_apply,matchC,matchC,
      advance_apply B _ _ _ (by simp)]
    simp
  · simp [delay,compress,hx,advance_zero]

open SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
open Specs.Geo06.TubularParametrizations
variable (N : NormalBundle S T Subtype.val)
local notation "Z" => NormalTotal N
attribute [local instance] normalTopology

/-- A choice of normal transport above time compression. -/
abbrev Transport := ∀ x : s, NormalFiber N x ≃ₗ[ℝ] NormalFiber N (compress D x)

variable (P : Transport D N) (τ : NormalizedTube N)

def move (z : Z) : Z := ⟨compress D z.proj,P z.proj z.snd⟩

/-- First apply the old tube at the compressed base, then restore the elapsed
time in the given ambient collar. Only the valid locus will be used. -/
def corrected (z : Z) : Y :=
  advance B (delay D z.proj) (τ.tube.map (move D N P z))

include matchC in
theorem corrected_zero (x : s) : corrected D B N P τ ⟨x,0⟩ = x.val := by
  simp only [corrected,move,(P x).map_zero,τ.tube.zero_eq]
  exact restore D B h matchC x

private theorem same_image (p q : s) (a b : s) (he : a = b)
    (U : NormalFiber N p ≃ₗ[ℝ] NormalFiber N a) (V : NormalFiber N q ≃ₗ[ℝ] NormalFiber N b) :
    ∃ L : NormalFiber N p ≃ₗ[ℝ] NormalFiber N q, ∀ v,
      (⟨b,V (L v)⟩ : Z) = ⟨a,U v⟩ := by
  subst b
  exact ⟨U.trans V.symm,fun v => by simp⟩

theorem move_product (p : intrinsicBoundary S) (t : CollarTime) (ht : t.val ≤ 1/3) :
    ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (D.toHomeomorph (p,t)).val,
      ∀ v, move D N P ⟨(D.toHomeomorph (p,t)).val,L v⟩ = move D N P ⟨p.val,v⟩ := by
  have eq : compress D p.val = compress D (D.toHomeomorph (p,t)).val := by
    rw [compress_boundary,compress_apply,compressTime_zero _ ht,D.zero_section]
  obtain ⟨L,hL⟩ := same_image N _ _ _ _ eq (P p.val) (P (D.toHomeomorph (p,t)).val)
  exact ⟨L,hL⟩

def valid (z : Z) : Prop :=
  move D N P z ∈ τ.tube.source ∧
  (delay D z.proj ≠ 0 → τ.tube.map (move D N P z) ∈ B.neighborhood ∧
    height B (τ.tube.map (move D N P z)) + delay D z.proj < 1)

variable (hb : ∀ z ∈ τ.tube.source, τ.tube.map z ∈ intrinsicBoundary T ↔
    z.proj ∈ intrinsicBoundary S)

include hb in
theorem corrected_boundary (z : Z) (hz : valid D B N P τ z) :
    corrected D B N P τ z ∈ intrinsicBoundary T ↔ z.proj ∈ intrinsicBoundary S := by
  unfold corrected
  by_cases he : delay D z.proj = 0
  · rw [he,advance_zero,hb _ hz.1]
    change compress D z.proj ∈ intrinsicBoundary S ↔ _
    rw [(delay_eq_zero_iff D _).mp he]
  · rw [advance_boundary_iff B _ (hz.2 he).1 _ (delay_nonneg D _) (hz.2 he).2]
    exact ⟨fun h => (he h.2).elim,fun h =>
      (he ((delay_eq_zero_iff D _).mpr (compress_boundary D ⟨_,h⟩))).elim⟩

include hb in
theorem corrected_product (p : intrinsicBoundary S) (t : CollarTime) (ht : t.val ≤ 1/3) :
    ∃ L : NormalFiber N p.val ≃ₗ[ℝ] NormalFiber N (D.toHomeomorph (p,t)).val,
      ∀ v, move D N P ⟨(D.toHomeomorph (p,t)).val,L v⟩ = move D N P ⟨p.val,v⟩ ∧
        (valid D B N P τ ⟨p.val,v⟩ →
          ∃ hy : corrected D B N P τ ⟨p.val,v⟩ ∈ intrinsicBoundary T,
            corrected D B N P τ ⟨(D.toHomeomorph (p,t)).val,L v⟩ =
              (B.toHomeomorph (⟨_,hy⟩,t)).val) := by
  obtain ⟨L,hL⟩ := move_product D N P p t ht
  refine ⟨L,fun v => ⟨hL v,fun hv => ?_⟩⟩
  have hy := (corrected_boundary D B N P τ hb _ hv).mpr p.property
  refine ⟨hy,?_⟩
  rw [← advance_boundary B ⟨_,hy⟩ t]
  have hz := (delay_eq_zero_iff D p.val).mpr (compress_boundary D p)
  have ht' : delay D (D.toHomeomorph (p,t)).val = t.val := by
    rw [delay_apply,compressTime_zero _ ht]
    exact sub_zero _
  simp only [corrected,ht',hL,hz,advance_zero]

include matchC in
theorem valid_zero (x : s) : valid D B N P τ ⟨x,0⟩ := by
  simp only [valid,move,(P x).map_zero,τ.tube.zero_eq]
  refine ⟨τ.tube.zero_mem _,fun hn => ?_⟩
  have hx : x ∈ D.neighborhood := by
    by_contra hx
    exact hn (by simp [delay,compress,hx])
  obtain ⟨⟨q,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
  rw [← show (D.toHomeomorph (q,t)).val = x from congrArg Subtype.val he,
    delay_apply,compress_apply,matchC,height_apply,add_sub_cancel]
  exact ⟨(B.toHomeomorph _).property,t.property.2⟩

open SmoothManifolds.TangentData
local notation "A" => Specs.Geo06.TubularParametrizations.normalBundle N

include matchC hb in
theorem globalizeCorrected [CompactSpace s] (hnm : n ≤ m) (hi : IsSmoothMap S T Subtype.val)
    (O : Set Z) (ho : IsOpen O) (hz : ∀ p : s, (⟨p,0⟩ : Z) ∈ O)
    (hv : ∀ z ∈ O, valid D B N P τ z)
    (vertical : ∀ p : s, ∀ v : NormalFiber N p, ∃ w,
      CurveRepresentsDerivation T p.val .twoSided (fun t => corrected D B N P τ ⟨p,t • v⟩) w ∧
      normalProjection N p w = v)
    (smooth : ManifoldSmoothOn (A).totalManifold.smoothStructure.val T.smoothStructure.val
      (corrected D B N P τ) O)
    (g : SmoothFiberMetric A) (sq : Z → ℝ)
    (hg : ∀ z : Z, g.form z.proj z.snd z.snd = sq (move D N P z)) :
    HasProductTube D B N := by
  refine ofBoundaryProduct N D B hnm hi _ O ho hz (corrected_zero D B h matchC N P τ)
    vertical smooth (fun z hz => corrected_boundary D B N P τ hb z (hv z hz))
    g (1/3) (by norm_num) ?_
  intro p t ht
  obtain ⟨L,hL⟩ := corrected_product D B N P τ hb p t ht.le
  refine ⟨L,fun v => ⟨?_,fun h₁ _ => (hL v).2 (hv _ h₁)⟩⟩
  exact (hg ⟨_,L v⟩).trans ((congrArg sq (hL v).1).trans (hg ⟨_,v⟩).symm)
end Pair
end IndexGeometry.GEO12.Support.Tube.Collar

namespace IndexGeometry.GEO12.Support.Tube
open SmoothManifolds.FrameData
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Collar
open private constant_frame_section_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.NeatNormalBundle

section Pull
variable {n k : ℕ} {a : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {S : SmoothManifold n a X} {ι : Type} {E : X → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    (B : SmoothVectorBundle S k ι E)
local notation "Z" => Bundle.TotalSpace (Euclidean k) E

/-- Pull back a fiber metric along smooth total transport. Polarization
expresses the local Gram matrix using only squared lengths. -/
theorem pullMetric (f : X → X) (L : ∀ p, E p ≃ₗ[ℝ] E (f p))
    (hs : IsSmoothMap B.totalManifold B.totalManifold
      (fun z : Z => (⟨f z.proj,L z.proj z.snd⟩ : Z))) :
    ∃ (g : SmoothFiberMetric B) (sq : Z → ℝ), ∀ z : Z,
      g.form z.proj z.snd z.snd = sq ⟨f z.proj,L z.proj z.snd⟩ := by
  obtain ⟨g⟩ := SmoothManifolds.BundleMetrics.exists_smoothFiberMetric B
  let F (x : X) := (g.form (f x)).comp (L x).toLinearMap (L x).toLinearMap
  have sym (p : X) (v w : E p) : F p v w = F p w v := g.symmetric _ _ _
  refine ⟨⟨F,sym,fun p v hv => g.positive _ _ ((L p).map_ne_zero_iff.mpr hv),?_⟩,
    fun z => g.form z.proj z.snd z.snd,fun _ => rfl⟩
  intro i j l x hx
  let e (v : Euclidean k) (p : X) := (B.trivialization i).symm p v
  have H (v : Euclidean k) : VectorSmoothAt S.smoothStructure.val
      (fun p => F p (e v p) (e v p)) x := by
    have h := SmoothManifolds.manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (constant_frame_section_smooth B i v x hx) (hs _)
    exact VectorSmoothAt.comp B.totalManifold.smoothStructure.property.1.1
      (metricSquare g _) h
  let u : Euclidean k := Pi.single j 1
  let v : Euclidean k := Pi.single l 1
  apply (((H (u+v)).prod ((H u).prod (H v))).postcomp
    (h := fun z : ℝ × ℝ × ℝ => (z.1-z.2.1-z.2.2)/2) (by fun_prop)).congr
  filter_upwards [(JointTopology.STubeShrink.baseOpen B i).mem_nhds hx] with p hp
  have ha : e (u+v) p = e u p + e v p := by
    simp only [e,← B.fiberCoordinates_symm_apply i p hp,map_add]
  change (F p (e (u+v) p) (e (u+v) p) - F p (e u p) (e u p) -
    F p (e v p) (e v p))/2 = F p (e u p) (e v p)
  simp only [ha,map_add,LinearMap.add_apply]
  rw [sym p (e v p) (e u p)]
  ring
end Pull

section Shift
variable {m : ℕ} {b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {T : SmoothManifold m b Y} (B : SmoothCollar T)

private def decode (w : B.neighborhood) (y : Y) : CollarSource T := by
  classical
  exact B.toHomeomorph.symm (if h : y ∈ B.neighborhood then ⟨y,h⟩ else w)

private theorem decode_eq (w z : B.neighborhood) :
    decode B w z.val = B.toHomeomorph.symm z := by
  simp only [decode,dite_eq_left z.property,Subtype.coe_eta]

private theorem decode_cont (w : B.neighborhood) : ContinuousAt (decode B w) w.val := by
  apply B.isOpen_neighborhood.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
  rw [show decode B w ∘ Subtype.val = B.toHomeomorph.symm from funext (decode_eq B w)]
  exact B.toHomeomorph.symm.continuous.continuousAt

private theorem decode_ext (w : B.neighborhood) (e a : ModelChart m b Y)
    (he : e ∈ T.smoothStructure.val) (ha : a ∈ T.smoothStructure.val)
    (hw : w.val ∈ e.source) (hq : (decode B w w.val).1.val ∈ a.source) :
    LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e y).val)
      (collarCoordinates a ∘ decode B w) w.val := by
  rw [decode_eq] at hq
  obtain ⟨U,ho,hm,F,hF,eq⟩ := B.smooth_inverse e a he ha w hw hq
  refine ⟨U,ho,hm,F,hF,?_⟩
  rw [← B.isOpen_neighborhood.isOpenEmbedding_subtypeVal.map_nhds_eq w]
  apply eventually_map.mpr
  filter_upwards [eq] with z hz
  change F (e z.val).val = collarCoordinates a (decode B w z.val)
  rw [decode_eq]
  exact hz

theorem height_smoothAt {y : Y} (hy : y ∈ B.neighborhood) :
    VectorSmoothAt T.smoothStructure.val (height B) y := by
  let w : B.neighborhood := ⟨y,hy⟩
  have eq : (fun z => (decode B w z).2.val) =ᶠ[𝓝 y] height B := by
    filter_upwards [B.isOpen_neighborhood.mem_nhds hy] with z hz
    simp only [height,decode,dite_eq_left hz]
  refine ⟨(continuous_subtype_val.continuousAt.comp (decode_cont B w).snd).congr eq,?_⟩
  intro e he hw
  obtain ⟨a,ha,hq⟩ := T.smoothStructure.property.1.1 (decode B w w.val).1.val
  obtain ⟨U,ho,hm,F,hF,hEq⟩ := decode_ext B w e a he ha hw hq
  refine ⟨U,ho,hm,fun v => F v (Fin.last (m-1)),
    (contDiff_apply ℝ _ _).comp_contDiffOn hF,?_⟩
  filter_upwards [hEq,eq] with z hz heq
  rw [hz,← heq]
  simp [collarCoordinates]

private def setTime (n : ℕ) (z : Euclidean (n+1) × ℝ) : Euclidean (n+1) :=
  Fin.snoc (fun i => z.1 i.castSucc) z.2

private theorem setTime_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (setTime n) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [setTime,Fin.snoc_last,Fin.snoc_castSucc] <;>
    fun_prop

variable {k : ℕ} {d : SmoothManifolds.ModelKind} {X : Type} [TopologicalSpace X]
    {R : SmoothManifold k d X}

theorem advance_smoothAt {f : X → Y} {u : X → ℝ} {x : X}
    (hf : ManifoldSmoothAt R.smoothStructure.val T.smoothStructure.val f x)
    (hu : VectorSmoothAt R.smoothStructure.val u x)
    (hx : f x ∈ B.neighborhood) (hn : ∀ y, 0 ≤ u y)
    (hlt : height B (f x) + u x < 1) :
    ManifoldSmoothAt R.smoothStructure.val T.smoothStructure.val
      (fun y => advance B (u y) (f y)) x := by
  classical
  let w : B.neighborhood := ⟨f x,hx⟩
  let t := fun y => height B (f y) + u y
  have ht : VectorSmoothAt R.smoothStructure.val t x :=
    ((VectorSmoothAt.comp T.smoothStructure.property.1.1
      (f := height B) (height_smoothAt B hx) hf).prod hu).postcomp
        (contDiff_fst.add contDiff_snd)
  have near : ∀ᶠ y in 𝓝 x, f y ∈ B.neighborhood ∧ t y ∈ Ico (0:ℝ) 1 := by
    filter_upwards [hf.1.preimage_mem_nhds (B.isOpen_neighborhood.mem_nhds hx),
      ht.1.eventually (gt_mem_nhds hlt)] with y hy hlt'
    refine ⟨hy,add_nonneg ?_ (hn y),hlt'⟩
    change f y ∈ B.neighborhood at hy
    rw [height,dite_eq_left hy]
    exact (B.toHomeomorph.symm ⟨_,hy⟩).2.property.1
  let τ : X → CollarTime := fun y => if h : t y ∈ Ico (0:ℝ) 1 then ⟨_,h⟩ else timeZero
  have te : (fun y => (τ y).val) =ᶠ[𝓝 x] t := by
    filter_upwards [near] with y hy
    simp only [τ,dite_eq_left hy.2]
  have tc : ContinuousAt τ x := by
    apply tendsto_subtype_rng.mpr
    rw [show (τ x).val = t x from te.eq_of_nhds]
    exact ht.1.tendsto.congr' te.symm
  let g : X → CollarSource T := fun y => ((decode B w (f y)).1,τ y)
  have hdw : ContinuousAt (decode B w) (f x) := decode_cont B w
  have gc : ContinuousAt g x :=
    (hdw.comp hf.1).fst.prodMk_nhds tc
  have eq : (fun y => (B.toHomeomorph (g y)).val) =ᶠ[𝓝 x]
      fun y => advance B (u y) (f y) := by
    filter_upwards [near] with y hy
    have hty := hy.2
    simp only [t,height,dite_eq_left hy.1] at hty
    simp only [g,τ,dite_eq_left hy.2,advance,decode,dite_eq_left hy.1,dite_eq_left hty]
    simp only [t,height,dite_eq_left hy.1]
  apply SmoothManifolds.manifoldContDiffAt_congr _ eq
  refine ⟨continuous_subtype_val.continuousAt.comp
    (B.toHomeomorph.continuous.continuousAt.comp gc),?_⟩
  intro c hc a ha hcx hax
  obtain ⟨e,he,hex⟩ := T.smoothStructure.property.1.1 (f x)
  obtain ⟨b',hb,hq⟩ := T.smoothStructure.property.1.1 (g x).1.val
  have hd := (SmoothManifolds.LocalCoordinateExtension.precomp (decode_ext B w e b' he hb hex hq)
    hf.1 rfl).comp (hf.2 c hc e he hcx hex)
  apply (SmoothManifolds.LocalCoordinateExtension.precomp
    (B.smooth_forward b' a hb ha (g x) hq hax) gc rfl).comp
  obtain ⟨U,ho,hm,F,hF,heq⟩ := hd
  obtain ⟨V,hV,hxV,H,hH,hEq⟩ := ht.2 c hc hcx
  refine ⟨U ∩ V,ho.inter hV,⟨hm,hxV⟩,fun z => setTime (m-1) (F z,H z),
    (setTime_smooth _).comp_contDiffOn
      ((hF.mono inter_subset_left).prodMk (hH.mono inter_subset_right)),?_⟩
  filter_upwards [heq,hEq,te] with y h1 h2 h3
  rw [h1,h2,← h3]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [setTime,g,collarCoordinates]
end Shift

section CorrectedSmooth
variable {n m : ℕ} {a b : SmoothManifolds.ModelKind} {Y : Type} [TopologicalSpace Y]
    {s : Set Y} {S : SmoothManifold n a s} {T : SmoothManifold m b Y}
    (D : SmoothCollar S) (B : SmoothCollar T)
open Specs.Geo06.NeatNormalBundle
variable (h : Subtype.val ⁻¹' intrinsicBoundary T = intrinsicBoundary S)
    (matchC : ∀ p t, (D.toHomeomorph (p,t)).val.val =
      (B.toHomeomorph (boundaryInclusion h p,t)).val)

theorem delay_smoothAt {x : s} (hx : x ∈ D.neighborhood) :
    VectorSmoothAt S.smoothStructure.val (delay D) x := by
  have hm : compress D x ∈ D.neighborhood := by
    rw [compress,dite_eq_left hx]
    exact (D.toHomeomorph _).property
  exact ((height_smoothAt D hx).prod (VectorSmoothAt.comp S.smoothStructure.property.1.1
    (f := height D) (height_smoothAt D hm) (compress_smoothAt D hx))).postcomp
      (contDiff_fst.sub contDiff_snd)

open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
open Specs.Geo06.TubularParametrizations
variable (N : NormalBundle S T Subtype.val)
local notation "Z" => NormalTotal N
local notation "A" => Specs.Geo06.TubularParametrizations.normalBundle N
attribute [local instance] normalTopology
variable (P : Transport D N) (τ : NormalizedTube N)

/- At zero the corrected height is the original collar time, strictly below one.
Outside the collar, the compact strip where time can change is locally avoided. -/
include matchC in
theorem corrected_locus [CompactSpace s]
    (hs : IsSmoothMap (A).totalManifold (A).totalManifold (move D N P)) (x : s) :
    ∀ᶠ z in 𝓝 (⟨x,0⟩ : Z), valid D B N P τ z ∧
      ManifoldSmoothAt (A).totalManifold.smoothStructure.val T.smoothStructure.val
        (corrected D B N P τ) z := by
  let z₀ : Z := ⟨x,0⟩
  let f := τ.tube.map ∘ move D N P
  have ez : f z₀ = (compress D x).val := by
    simp only [f,Function.comp_apply,z₀,move,(P x).map_zero,τ.tube.zero_eq]
  have h0 := (valid_zero D B h matchC N P τ x).1
  have hn : ∀ᶠ z in 𝓝 z₀, move D N P z ∈ τ.tube.source :=
    (hs z₀).1.eventually (τ.tube.open_source.mem_nhds h0)
  have sf (z : Z) (hz : move D N P z ∈ τ.tube.source) :
      ManifoldSmoothAt (A).totalManifold.smoothStructure.val T.smoothStructure.val f z :=
    SmoothManifolds.manifoldContDiffAt_comp (A).totalManifold.smoothStructure.property.1.1
      (hs z) (τ.tube.smooth _ hz)
  have hp := (A).projection_smooth
  by_cases hx : x ∈ D.neighborhood
  · have hy : f z₀ ∈ B.neighborhood ∧ height B (f z₀) + delay D x < 1 := by
      rw [ez]
      obtain ⟨⟨q,t⟩,he⟩ := D.toHomeomorph.surjective ⟨x,hx⟩
      have he' : (D.toHomeomorph (q,t)).val = x := congrArg Subtype.val he
      rw [← he',delay_apply,compress_apply,matchC,height_apply,add_sub_cancel]
      exact ⟨(B.toHomeomorph _).property,t.property.2⟩
    have sd (z : Z) (hz : z.proj ∈ D.neighborhood) :
        VectorSmoothAt (A).totalManifold.smoothStructure.val (fun w : Z => delay D w.proj) z :=
      VectorSmoothAt.comp S.smoothStructure.property.1.1
        (f := delay D) (delay_smoothAt D hz) (hp z)
    have hc := (sf z₀ h0).1
    have ht := ((height_smoothAt B hy.1).1.comp hc).add (sd z₀ hx).1
    filter_upwards [hn,(hp z₀).1.eventually (D.isOpen_neighborhood.mem_nhds hx),
      hc.eventually (B.isOpen_neighborhood.mem_nhds hy.1),
      ht.eventually (gt_mem_nhds hy.2)] with z hz hD hB hlt
    exact ⟨⟨hz,fun _ => ⟨hB,hlt⟩⟩,advance_smoothAt B (sf z hz) (sd z hD)
      hB (fun w => delay_nonneg D w.proj) hlt⟩
  · let := S.topologicalManifold.hausdorff
    have hout : x ∉ strip D (2/3) := by
      rintro ⟨w,_,rfl⟩
      exact hx (D.toHomeomorph w).property
    have ho := (strip_compact D (r := 2/3) (by norm_num)).isClosed.isOpen_compl
    have eq (w : Z) (hw : w.proj ∉ strip D (2/3)) : delay D w.proj = 0 :=
      (delay_eq_zero_iff D _).mpr (compress_outside D hw)
    filter_upwards [hn,(hp z₀).1.eventually (ho.mem_nhds hout)] with z hz hz'
    refine ⟨⟨hz,fun he => (he (eq z hz')).elim⟩,
      SmoothManifolds.manifoldContDiffAt_congr (sf z hz) ?_⟩
    filter_upwards [(hp z).1.eventually (ho.mem_nhds hz')] with w hw
    rw [corrected,eq w hw,advance_zero]
    rfl

/- Compression is locally the identity away from the source collar. On the
collar the ambient and source time changes agree. The induced map on normal
quotients gives the required transport, including where time is collapsed. -/
include matchC in
private theorem transport_normalized [CompactSpace s] (hi : IsSmoothEmbedding S T Subtype.val)
    (hnm : n < m) (hne : (intrinsicBoundary S).Nonempty) :
    ∃ Q : Transport D N,
      IsSmoothMap (A).totalManifold (A).totalManifold (move D N Q) ∧
      ∀ x : s, ∀ v : NormalFiber N x, ∃ w,
        CurveRepresentsDerivation T x.val .twoSided
          (fun t => corrected D B N Q τ ⟨x,t • v⟩) w ∧
        normalProjection N x w = v := by
  have hr (x : s) (hx : x ∉ D.neighborhood) : compress D x = x := by
    simp [compress,hx]
  have hu (x : s) (hx : x ∉ D.neighborhood) : delay D x = 0 := by
    rw [delay,hr x hx,sub_self]
  obtain ⟨Q,hQ,hmove⟩ := CollarTransport.existsTransport S T D B h hi matchC hnm hne
    compressTime compressTime_le compressTime_id (compress D) (compress_smooth D) hr
    (compress_apply D) (compress B) (fun _ => compress_smoothAt B) (compress_apply B) N
  refine ⟨Q,hmove,?_⟩
  intro x v
  have vert := CollarVertical.correctedVertical S T D B h hi matchC hnm hne
    compressTime compressTime_le compressTime_id (compress D) (compress_smooth D) hr
    (compress_apply D) (compress B) (fun _ => compress_smoothAt B) (compress_apply B) N Q hQ
    (delay D) hu (delay_apply D) (advance B) (advance_zero B) (advance_apply B) τ x v
  simp only [corrected,move,(Q x).map_smul]
  exact vert

/- The corrected map has smooth germs on a neighborhood of the zero section.
Pulling the metric back by transport makes the shrinking disks agree for
all times in the smaller collar. -/
include matchC in
theorem positiveRank [CompactSpace s] (hi : IsSmoothEmbedding S T Subtype.val)
    (hnm : n < m) (hne : (intrinsicBoundary S).Nonempty) :
    HasProductTube D B N := by
  obtain ⟨tube,hb⟩ := boundaryTube D B N h matchC hi
  obtain ⟨Q,hmove,hvert⟩ := transport_normalized D B h matchC N tube hi hnm hne
  obtain ⟨g,sq,hg⟩ := pullMetric A (compress D) Q hmove
  let V : Set Z := {z | valid D B N Q tube z ∧
    ManifoldSmoothAt (A).totalManifold.smoothStructure.val T.smoothStructure.val
      (corrected D B N Q tube) z}
  have hz (x : s) : (⟨x,0⟩ : Z) ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr (corrected_locus D B h matchC N Q tube hmove x)
  have good (z : Z) (hz : z ∈ interior V) : z ∈ V := interior_subset hz
  exact globalizeCorrected D B h matchC N Q tube hb hnm.le hi.1 (interior V) isOpen_interior
    hz (fun z hz => (good z hz).1) hvert (fun z hz => (good z hz).2) g sq hg

end CorrectedSmooth
end Collar

/-- A normalized tube with a product restriction along the specified collars. -/
theorem collared : Specs.IndexGeometry.GEO12.Tube.collared := by
  intro n m a b Y _ s _ S T D B h hi hm N
  by_cases hn : n < m
  · by_cases he : (intrinsicBoundary S).Nonempty
    · exact Collar.positiveRank D B h hm N hi hn he
    · exact Collar.emptyBoundary D B N h hi (Set.not_nonempty_iff_eq_empty.mp he)
  · exact Collar.zeroRank D B N h hm hi (le_of_not_gt hn)

end IndexGeometry.GEO12.Support.Tube
