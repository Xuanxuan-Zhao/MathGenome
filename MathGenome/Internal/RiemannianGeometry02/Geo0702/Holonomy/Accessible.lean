import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitAtlas
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HorizontalPaths
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Accessible
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussLemma

/-! # The accessible orbit of an orthonormal frame

Generate the orbit by horizontal lifts of base coordinate fields. A horizontal
curve stays in each centered plaque locally by uniqueness for its transverse
equation. Its recovered plaque parameters give smoothness in the immersed atlas.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
noncomputable section

namespace Geo0702.Holonomy.Accessible

open Set Bundle Filter
open scoped Topology
open SmoothManifolds (differential manifoldContDiff_comp differential_comp)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
  SmoothManifolds.PathIntegrationData
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.HorizontalPaths
open Specs.Geo0702.Holonomy.Accessible
open Geo0702.Holonomy.OrbitData
open scoped Matrix

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}

local notation "P" => {p : FrameTotal g // True}

/-- The distribution contains the horizontal subspace, since a chart's
coordinate vectors lift to a basis of that subspace. -/
theorem horizontalSpace_le_distribution (X : CoordinateLiftFamily F ω) (p : P) :
    letI := F.topology
    horizontalSpace F.bundle ω.connection p ≤ distribution X.field p := by
  letI := F.topology
  obtain ⟨i, hi⟩ := X.covers (F.bundle.proj p)
  let e := SmoothManifolds.coordinateDerivationEquiv S (F.bundle.proj p) (X.charts i) (X.charts_mem i) hi
  have he : IsChartCoordinates S (F.bundle.proj p) (X.charts i) e :=
    SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates _ _ _ _ _
  let b := (Pi.basisFun ℝ (Fin n)).map (e.symm.trans (ω.horizontalLift p))
  have hb (j : Fin n) : (b j).val ∈ distribution X.field p := by
    have hj : p ∈ (X.field (i, j)).domain := by
      change p ∈ ((X.field (i, j)).domain : Set P)
      rw [X.domain]
      exact hi
    let q : (X.field (i, j)).domain := ⟨p, hj⟩
    have hq := field_mem_distribution X.field (i, j) q
    have hval := X.lifts i j q e he
    have hm : (ω.horizontalLift q.val (e.symm (Pi.single j 1))).val ∈
        distribution X.field q.val := hval ▸ hq
    simpa only [b, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.trans_apply] using hm
  intro w hw
  let z : horizontalSpace F.bundle ω.connection p := ⟨w, hw⟩
  have hz := congrArg (horizontalSpace F.bundle ω.connection p).subtype (b.sum_repr z)
  change (horizontalSpace F.bundle ω.connection p).subtype
      (∑ j, b.repr z j • b j) = w at hz
  rw [map_sum] at hz
  rw [← hz]
  exact Submodule.sum_mem _ fun j _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hb j)

/-- The orbit projection has everywhere surjective differential. -/
theorem orbitProjection_differential_surjective
    (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) :
    letI := F.topology
    letI := D.topology
    ∃ h : IsSmoothMap D.manifold S (fun q => F.bundle.proj q.val),
      ∀ q, Function.Surjective
        (differential D.manifold S (fun q => F.bundle.proj q.val) h q) := by
  letI := F.topology
  letI := D.topology
  let proj : ↥(orbit X.field u₀) → M := F.bundle.proj ∘ Subtype.val
  have hp : IsSmoothMap D.manifold S proj :=
    manifoldContDiff_comp _ _ _ _ F.bundle.totalManifold.smoothStructure.property.1.1
      _ _ D.inclusion_smooth F.bundle.smooth_proj
  refine ⟨hp, ?_⟩
  intro q x
  let U := differential D.manifold F.bundle.totalManifold Subtype.val D.inclusion_smooth q
  have hw : (ω.horizontalLift q.val x).val ∈ LinearMap.range U := by
    have hRange : LinearMap.range U = distribution X.field q.val :=
      (D.inclusion_tangent q).2
    exact hRange.symm ▸
      (horizontalSpace_le_distribution X q.val (ω.horizontalLift q.val x).property)
  obtain ⟨w, hw⟩ := hw
  refine ⟨w, ?_⟩
  have hcomp : IsDifferential D.manifold S proj q
      ((projectionDifferential F q.val).comp U) :=
    differential_comp _ _ _ _ _ D.inclusion_smooth F.bundle.smooth_proj q _ _
      (SmoothManifolds.differential_spec _ _ _ _ _)
      (SmoothManifolds.differential_spec _ _ _ _ _)
  have heq : differential D.manifold S proj hp q =
      (projectionDifferential F q.val).comp U := by
    exact (SmoothManifolds.differential_exists _ _ _ hp q).unique
      (SmoothManifolds.differential_spec _ _ _ _ _) hcomp
  change differential D.manifold S proj hp q w = x
  rw [heq, LinearMap.comp_apply, hw]
  exact ω.horizontalLift_projects q.val x

section CoordinateFields

open P202.MetricData (tangentStructure tangentRealization)
open SmoothManifolds.FrameData (VectorSmoothAt)

private theorem countable_smooth_chart_cover [Nonempty M] (S : SmoothManifold n .euclidean M) :
    ∃ chart : ℕ → ModelChart n .euclidean M,
      (∀ i, chart i ∈ S.smoothStructure.val) ∧ ∀ p, ∃ i, p ∈ (chart i).source := by
  classical
  letI := S.topologicalManifold.secondCountable
  choose e he hxe using S.smoothStructure.property.1.1
  obtain ⟨U, hU, hc⟩ := isLindelof_univ.elim_countable_subcover
    (fun p => (e p).source) (fun p => (e p).open_source)
    (by intro p _; exact mem_iUnion.mpr ⟨p, hxe p⟩)
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hc (mem_univ p))
  obtain ⟨f, hf⟩ := hU.exists_eq_range ⟨q, hq⟩
  refine ⟨e ∘ f, fun i => he _, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc (mem_univ x))
  rw [hf] at hy
  obtain ⟨i, rfl⟩ := hy
  exact ⟨i, hxy⟩

/-- A unit coordinate vector on the entire source of a base chart. -/
noncomputable def chartCoordinateSection
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) (j : Fin n) :
    LocalSection (tangentBundle S) e.source e.open_source := by
  let K := (tangentStructure S).fiberCoordinates
  let s (p : e.source) := (K.equiv e he p.val p.property).symm (Pi.single j 1)
  refine ⟨s, fun p => ?_⟩
  let i : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨e, he⟩
  have hi : p.val ∈ (tangentBundle S).baseSet i := by
    have h : (tangentBundle S).baseSet i = e.source := (tangentRealization S).baseSet i
    exact h.symm ▸ p.property
  apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates
    (B := tangentBundle S) (U := e.source) (hU := e.open_source) i s p hi
  have hcoord : SmoothManifolds.Frames.sectionCoordinates (tangentBundle S) e.source i s =
      fun _ => Pi.single j 1 := by
    funext q
    exact ((tangentRealization S).coordinates i q.val q.property (s q)).trans
      ((K.equiv e he q.val q.property).apply_symm_apply _)
  rw [hcoord]
  exact ⟨continuousAt_const, fun _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => Pi.single j 1, contDiffOn_const,
      EventuallyEq.rfl⟩⟩

open private restrictedChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData

private theorem openInclusion_coordinates
    {m : ℕ} {N : Type u} [TopologicalSpace N] (T : SmoothManifold m .euclidean N)
    (U : TopologicalSpace.Opens N) (p anchor : U)
    (d : ModelChart m .euclidean N) (hd : d ∈ T.smoothStructure.val) (hp : p.val ∈ d.source)
    (v : TangentSpace (Geo0702.Holonomy.OrbitData.openManifold T U) p) :
    let V := tangentStructure (Geo0702.Holonomy.OrbitData.openManifold T U)
    let W := tangentStructure T
    let e := d.subtypeRestr (s := U) ⟨anchor⟩
    let he := restrictedChart_mem U anchor hd
    W.fiberCoordinates.equiv d hd p.val hp
      (differential (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
        (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p v) =
      V.fiberCoordinates.equiv e he p (by simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp) v := by
  dsimp only
  obtain ⟨c, hc, hBc⟩ := (tangentStructure T).fiberCoordinates.isCoordinates d hd p.val hp
  obtain ⟨c', hc', hBc'⟩ := (tangentStructure (Geo0702.Holonomy.OrbitData.openManifold T U)).fiberCoordinates.isCoordinates
    _ (restrictedChart_mem U anchor hd) p (by simpa only [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp)
  ext j
  rw [hBc, hBc']
  exact SmoothManifolds.differential_spec (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
    (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p v (c j) (c' j)
    (fun x => (d x).val j) (hc j).symm (hc' j).symm

private theorem openInclusion_differential_bijective
    {m : ℕ} {N : Type u} [TopologicalSpace N] (T : SmoothManifold m .euclidean N)
    (U : TopologicalSpace.Opens N) (p : U) :
    Function.Bijective (differential (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
      (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p) := by
  obtain ⟨d, hd, hp⟩ := T.smoothStructure.property.1.1 p.val
  let V := tangentStructure (Geo0702.Holonomy.OrbitData.openManifold T U)
  let W := tangentStructure T
  let e := d.subtypeRestr (s := U) ⟨p⟩
  have hpe : p ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  let ev := V.fiberCoordinates.equiv e (restrictedChart_mem U p hd) p hpe
  let ew := W.fiberCoordinates.equiv d hd p.val hp
  have h (v : TangentSpace (Geo0702.Holonomy.OrbitData.openManifold T U) p) :
      ew (differential (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
        (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p v) = ev v :=
    openInclusion_coordinates T U p p d hd hp v
  constructor
  · intro v w hvw
    apply ev.injective
    rw [← h, ← h, hvw]
  · intro w
    exact ⟨ev.symm (ew w), ew.injective ((h _).trans (ev.apply_symm_apply _))⟩

private noncomputable def localFieldOfSection
    {m : ℕ} {N : Type u} [TopologicalSpace N] (T : SmoothManifold m .euclidean N)
    (U : TopologicalSpace.Opens N) (s : LocalSection (tangentBundle T) U U.isOpen) :
    LocalField T := by
  let R := Geo0702.Holonomy.OrbitData.openManifold T U
  let V := tangentStructure R
  let W := tangentStructure T
  letI := V.topology
  letI := W.topology
  let J (p : U) := LinearEquiv.ofBijective (differential R T Subtype.val
    (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p)
    (openInclusion_differential_bijective T U p)
  let w (p : U) := (J p).symm (s.val p)
  let f (p : U) : SmoothManifolds.TangentBundleData.TotalSpace T := ⟨p.val, s.val p⟩
  let A := openSubsetAtlas T.smoothStructure.val (U : Set N) U.isOpen
  have hA := SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
    T.smoothStructure.property.1 _ U.isOpen
  have hT := (tangentBundle T).totalManifold.smoothStructure.property
  have hmax : maximalExtension (⊤ : ℕ∞) (tangentBundle T).totalManifold.smoothStructure.val =
      (tangentBundle T).totalManifold.smoothStructure.val :=
    hT.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas hT.1)
      (SmoothManifolds.subset_maximalExtension hT.1)
  let sf (p : U) : TotalSpace (Euclidean m) (TangentSpace T) := ⟨p.val, s.val p⟩
  have hs : IsSmoothMap R (tangentBundle T).totalManifold sf := by
    unfold IsSmoothMap
    change ManifoldSmooth R.smoothStructure.val _ sf
    rw [show R.smoothStructure.val = maximalExtension (⊤ : ℕ∞) A from
      Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas T U, ← hmax]
    exact (SmoothManifolds.manifoldContDiff_maximalExtension_iff _ _ _ hA hT.1 _).mpr s.property
  have hf : IsSmoothMap R W.manifold f :=
    manifoldContDiff_comp _ _ _ _ hT.1.1 _ _ hs (tangentRealization T).smooth_to_original
  refine ⟨U, V, ⟨w, fun p => ?_⟩⟩
  obtain ⟨d, hd, hp⟩ := T.smoothStructure.property.1.1 p.val
  let e := d.subtypeRestr (s := U) ⟨p⟩
  have he : e ∈ R.smoothStructure.val := restrictedChart_mem U p hd
  have hpe : p ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  let k (q : U) := SmoothManifolds.TangentBundle.chartFiber W d hd (f q)
  have hk := SmoothManifolds.TangentBundle.chartFiber_smoothAt T W R f p d hd hp (hf p)
  have hbase := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) R.smoothStructure.val
    R.smoothStructure.property.1 p
  refine SmoothManifolds.TangentBundle.lift_smoothAt_of_coeff R V R
    (fun q => ⟨q, w q⟩) p e he hpe k hbase hk ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (d.open_source.mem_nhds hp)] with q hq
  have hqd : q.val ∈ d.source := hq
  have hqe : q ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hqd
  refine ⟨hqe, ?_⟩
  change k q = V.fiberCoordinates.equiv e he q hqe (w q)
  rw [show k q = W.fiberCoordinates.equiv d hd q.val hqd (s.val q) from
    SmoothManifolds.TangentBundle.chartFiber_eq T W d hd (f q) hqd]
  have hJ : differential R T Subtype.val
      (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) q (w q) = s.val q :=
    (J q).apply_symm_apply _
  exact hJ ▸ openInclusion_coordinates T U q p d hd hqd (w q)

private theorem localFieldOfSection_projects
    {m : ℕ} {N : Type u} [TopologicalSpace N] (T : SmoothManifold m .euclidean N)
    (U : TopologicalSpace.Opens N) (s : LocalSection (tangentBundle T) U U.isOpen)
    (p : U) :
    differential (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
        (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p
        ((localFieldOfSection T U s).field.val p) = s.val p := by
  let J := LinearEquiv.ofBijective (differential (Geo0702.Holonomy.OrbitData.openManifold T U) T Subtype.val
    (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion T U) p)
    (openInclusion_differential_bijective T U p)
  exact J.apply_symm_apply (s.val p)

/-- The countable base chart cover supplies genuine local generating fields
on the orthonormal frame bundle, with their actual open domains. -/
theorem coordinateLiftFamily_exists [Nonempty M] (F : FramePrincipal
    (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (conn : FrameConnection F C) : Nonempty (CoordinateLiftFamily F conn) := by
  letI := F.topology
  obtain ⟨e, he, hcover⟩ := countable_smooth_chart_cover S
  let U (i : ℕ) : TopologicalSpace.Opens P :=
    ⟨F.bundle.proj ⁻¹' (e i).source, (e i).open_source.preimage F.bundle.continuous_proj⟩
  let field (i : ℕ) (j : Fin n) := chartCoordinateSection (e i) (he i) j
  let lift (i : ℕ) (j : Fin n) :
      LocalSection (tangentBundle F.bundle.totalManifold) (U i) (U i).isOpen :=
    ⟨fun p => (conn.horizontalLift p.val
      ((field i j).val ⟨F.bundle.proj p.val, p.property⟩)).val,
      conn.horizontalLift_smooth (field i j)⟩
  refine ⟨{
    charts := e
    charts_mem := he
    covers := hcover
    field := fun ij => localFieldOfSection F.bundle.totalManifold (U ij.1) (lift ij.1 ij.2)
    domain := fun _ _ => rfl
    lifts := ?_
  }⟩
  intro i j p E₀ hE₀
  have hproj := localFieldOfSection_projects F.bundle.totalManifold (U i) (lift i j) p
  refine hproj.trans ?_
  have hcoord : (tangentStructure S).fiberCoordinates.equiv (e i) (he i)
      (F.bundle.proj p.val) p.property = E₀ :=
    SmoothManifolds.TangentBundle.chartCoordinates_unique
      ((tangentStructure S).fiberCoordinates.isCoordinates (e i) (he i) _ p.property) hE₀
  change (conn.horizontalLift p.val
      (((tangentStructure S).fiberCoordinates.equiv (e i) (he i)
        (F.bundle.proj p.val) p.property).symm (Pi.single j 1))).val = _
  rw [hcoord]

open Geo0702.Holonomy.OrbitPlaques (ambientFieldValue)

/-- A generating field admits a smooth coordinate representative near every
point of its domain, in any chart containing that point. -/
theorem localField_coordinate_extension
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    (Y : LocalField T) (p : Y.domain) (d : ModelChart m .euclidean N)
    (hd : d ∈ T.smoothStructure.val) (hp : p.val ∈ d.source) :
    ∃ (U : Set (Euclidean m)) (v : Euclidean m → Euclidean m),
      IsOpen U ∧ (d p.val).val ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) v U ∧
      ∀ᶠ q in 𝓝 p.val, ∃ hq : q ∈ Y.domain, ∃ hqd : q ∈ d.source,
        v (d q).val = (tangentStructure T).fiberCoordinates.equiv d hd q hqd
          (ambientFieldValue Y ⟨q, hq⟩) := by
  let R := Geo0702.Holonomy.OrbitData.openManifold T Y.domain
  let e := d.subtypeRestr (s := Y.domain) ⟨p⟩
  have he : e ∈ R.smoothStructure.val := restrictedChart_mem Y.domain p hd
  have hep : p ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hp
  let f (q : Y.domain) : SmoothManifolds.TangentBundleData.TotalSpace R := ⟨q, Y.field.val q⟩
  letI := Y.bundle.topology
  have h := SmoothManifolds.TangentBundle.chartFiber_smoothAt R Y.bundle R f p e he hep
    (Y.field.smooth p)
  obtain ⟨U, hU, hpU, v, hv, heq⟩ := h.2 e he hep
  refine ⟨U, v, hU, hpU, hv, ?_⟩
  rw [← Y.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p]
  change ∀ᶠ q : Y.domain in 𝓝 p, ∃ hq : q.val ∈ Y.domain, ∃ hqd : q.val ∈ d.source,
    v (d q.val).val = (tangentStructure T).fiberCoordinates.equiv d hd q.val hqd
      (ambientFieldValue Y ⟨q.val, hq⟩)
  have hnear : ∀ᶠ q : Y.domain in 𝓝 p, q.val ∈ d.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hp)
  filter_upwards [hnear, heq] with q hqd hq
  refine ⟨q.property, hqd, ?_⟩
  have hqe : q ∈ e.source := by
    simpa only [e, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hqd
  have hE := SmoothManifolds.TangentBundle.chartCoordinates_unique
    (Y.bundle.fiberCoordinates.isCoordinates e he q hqe)
    ((tangentStructure R).fiberCoordinates.isCoordinates e he q hqe)
  change v (d q.val).val = _ at hq
  rw [hq, SmoothManifolds.TangentBundle.chartFiber_eq R Y.bundle e he (f q) hqe]
  change Y.bundle.fiberCoordinates.equiv e he q hqe (Y.field.val q) = _
  rw [hE]
  exact (openInclusion_coordinates T Y.domain q p d hd hqd (Y.field.val q)).symm

end CoordinateFields

section HorizontalTraces

open P202.CurveConnectionData (HasVelocityWithinAt)
open SmoothManifolds.PathIntegration (smoothOnInterval_congr concatenate_eq_left
  concatenate_eq_right continuousOn_of_smoothPieces)
open SmoothManifolds.TangentData (CurveSmoothAt curveParameterSet)
open Geo0702.Holonomy.OrbitPlaques (ambientFieldValue flow_at_zero flow_hasDerivAt)

private theorem flowTrace_smoothOnInterval
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    (Y : LocalField T) (p : N) (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {a b : ℝ} (hab : a ≤ b) (hdom : ∀ t ∈ Icc a b, (θ t, p) ∈ flowDomain Y) :
    SmoothOnInterval T (fun t => flowValue Y (θ t) p) a b := by
  let c (t : ℝ) := flowValue Y (θ t) p
  have hc (t : ℝ) (ht : t ∈ Icc a b) : ContinuousAt c t :=
    (flowValue_continuousAt Y (hdom t ht)).comp
      (f := fun x : ℝ => (θ x, p)) (hθ.continuous.continuousAt.prodMk continuousAt_const)
  refine ⟨hab, fun t ht => (hc t ht).continuousWithinAt, ?_⟩
  intro t ht hlt
  refine ⟨by simp, ?_, ?_⟩
  · have hshift : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
    have hct : ContinuousAt c ((fun h : ℝ => t + h) 0) := by simpa using hc t ht
    exact (hct.comp (f := fun h : ℝ => t + h) hshift.continuousAt).continuousWithinAt
  · intro d hd hcd
    obtain ⟨e, he, hpe⟩ := T.smoothStructure.property.1.1 p
    obtain ⟨U, hU, htu, G, hG, heq⟩ :=
      flowValue_chart_smooth Y (hdom t ht) he hd hpe hcd
    let v (h : ℝ) : ℝ × Euclidean m := (θ (t + h), (e p).val)
    have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
      (hθ.comp (contDiff_const.add contDiff_id)).prodMk contDiff_const
    refine ⟨v ⁻¹' U, hU.preimage hv.continuous, ?_, G ∘ v, ?_, ?_⟩
    · simpa [v] using htu
    · exact hG.comp hv.contDiffOn (fun _ h => h)
    · have htime : Tendsto (fun h : ℝ => (θ (t + h), p)) (𝓝 0) (𝓝 (θ t, p)) := by
        have hshift : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
        have htcont : Continuous (fun h : ℝ => (θ (t + h), p)) :=
          (hθ.continuous.comp hshift).prodMk continuous_const
        simpa only [add_zero] using (htcont.continuousAt (x := 0)).tendsto
      exact (heq.comp_tendsto htime).symm.filter_mono nhdsWithin_le_nhds

private theorem flowTrace_velocity
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    (Y : LocalField T) (p : N) {θ : ℝ → ℝ} {t θ' : ℝ}
    (hθ : HasDerivAt θ θ' t) (hdom : (θ t, p) ∈ flowDomain Y) (J : Set ℝ) :
    ∃ q : Y.domain, ∃ hq : q.val = flowValue Y (θ t) p,
    HasVelocityWithinAt T (fun v => flowValue Y (θ v) p) J t
      (θ' • (hq ▸ ambientFieldValue Y q)) := by
  let x := flowValue Y (θ t) p
  obtain ⟨d, hd, hx⟩ := T.smoothStructure.property.1.1 x
  let D := (P202.MetricData.tangentStructure T).fiberCoordinates
  obtain ⟨q, hq, hder⟩ := flow_hasDerivAt Y hdom d hd hx (D.isCoordinates d hd x hx)
  refine ⟨q, hq, ?_⟩
  refine ⟨?_, d, hd, hx, ?_⟩
  · exact ((flowValue_continuousAt Y hdom).comp (f := fun x : ℝ => (θ x, p))
      (hθ.continuousAt.prodMk continuousAt_const)).continuousWithinAt
  · have hv := (hder.scomp t hθ).hasDerivWithinAt (s := J)
    simpa only [map_smul, Function.comp_def] using hv


private theorem horizontal_mem_cast (F : FramePrincipal
    (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (ω : FrameConnection F C) {p q : P} (h : p = q) :
    letI := F.topology
    ∀ (w : TangentSpace F.bundle.totalManifold p),
      w ∈ horizontalSpace F.bundle ω.connection p →
      cast (congrArg (TangentSpace F.bundle.totalManifold) h) w ∈
        horizontalSpace F.bundle ω.connection q := by
  subst q
  exact fun _ hw => hw

private theorem horizontal_mem_rec (F : FramePrincipal
    (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (ω : FrameConnection F C) {p q : P} (h : p = q) :
    letI := F.topology
    ∀ (w : TangentSpace F.bundle.totalManifold p),
      w ∈ horizontalSpace F.bundle ω.connection p →
      (h ▸ w : TangentSpace F.bundle.totalManifold q) ∈
        horizontalSpace F.bundle ω.connection q := by
  subst q
  exact fun _ hw => hw

private theorem word_letter_horizontal (X : CoordinateLiftFamily F ω)
    (i : ℕ × Fin n) (p : P) (a τ : ℝ) :
    letI := F.topology
    (τ, p) ∈ flowDomain (X.field i) →
    let c := fun t => flowValue (X.field i) ((t - a) * τ) p
    c a = p ∧ c (a + 1) = flowValue (X.field i) τ p ∧
    SmoothOnInterval F.bundle.totalManifold c a (a + 1) ∧
    ∀ t ∈ Icc a (a + 1), ∃ w, HasVelocityWithinAt F.bundle.totalManifold c
      (Icc a (a + 1)) t w ∧ w ∈ horizontalSpace F.bundle ω.connection (c t) := by
  letI := F.topology
  intro hdom
  dsimp only
  obtain ⟨⟨s, q⟩, hs, hsq⟩ := hdom
  have he : s = τ := congrArg Prod.fst hsq
  have hp : q.val = p := congrArg Prod.snd hsq
  subst s p
  let Y := X.field i
  let T := F.bundle.totalManifold
  let θ (t : ℝ) := (t - a) * τ
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := (contDiff_id.sub contDiff_const).mul contDiff_const
  let I := ((maximalFlow Y).interval q).carrier
  have hI : Convex ℝ I :=
    convex_iff_ordConnected.mpr ((maximalFlow Y).interval q).ordConnected
  have hzero : 0 ∈ I :=
    (Specs.Geo0702.Holonomy.OrbitData.maximalFlow_isMaximal Y q).1
  have htime (t : ℝ) (ht : t ∈ Icc a (a+1)) : (θ t, q.val) ∈ flowDomain Y := by
    have htI : θ t ∈ I := by
      have h := hI hzero (show τ ∈ I from hs)
        (show 0 ≤ 1 - (t - a) by linarith [ht.2]) (sub_nonneg.mpr ht.1)
        (show 1 - (t - a) + (t - a) = 1 by ring)
      simpa [θ, smul_eq_mul] using h
    exact ⟨(θ t, q), htI, rfl⟩
  refine ⟨?_, ?_, flowTrace_smoothOnInterval Y q.val θ hθ (by linarith) htime, ?_⟩
  · simpa only [sub_self, zero_mul] using (flow_at_zero Y q).2
  · have ht : (a + 1 - a) * τ = τ := by ring
    rw [ht]
  · intro t ht
    have hd : HasDerivAt θ τ t := by
      simpa [θ] using ((hasDerivAt_id t).sub (hasDerivAt_const (x := t) (c := a))).mul_const τ
    obtain ⟨z, hz, hv⟩ := flowTrace_velocity Y q.val hd (htime t ht) (Icc a (a + 1))
    refine ⟨_, hv, ?_⟩
    apply Submodule.smul_mem
    have hbase : F.bundle.proj z.val ∈ (X.charts i.1).source := by
      have hmem : z.val ∈ ((X.field i).domain : Set P) := z.property
      rw [← (Prod.mk.eta : (i.1, i.2) = i), X.domain] at hmem
      exact hmem
    let D := SmoothManifolds.coordinateDerivationEquiv S (F.bundle.proj z.val) (X.charts i.1)
      (X.charts_mem i.1) hbase
    have hD := SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates S
      (F.bundle.proj z.val) (X.charts i.1) (X.charts_mem i.1) hbase
    have hLift : ambientFieldValue Y z ∈ horizontalSpace F.bundle ω.connection z.val := by
      obtain ⟨i, j⟩ := i
      change differential _ _ _ _ z _ ∈ _
      exact (X.lifts i j z D hD).symm ▸ (ω.horizontalLift z.val (D.symm (Pi.single j 1))).property
    exact horizontal_mem_rec F ω hz _ hLift

private def HorizontalPiece (F : FramePrincipal
    (fun k : ULift.{u} (O r) => (k.down : Mat r)) g (fun _ => True) L H)
    (conn : FrameConnection F C) (c : ℝ → P) (a b : ℝ) : Prop :=
  letI := F.topology
  SmoothOnInterval F.bundle.totalManifold c a b ∧
    ∀ t ∈ Icc a b, ∃ w, HasVelocityWithinAt F.bundle.totalManifold c (Icc a b) t w ∧
      w ∈ horizontalSpace F.bundle conn.connection (c t)

private theorem horizontalPiece_congr {c d : ℝ → P} {a b : ℝ}
    (hc : HorizontalPiece F ω c a b) (heq : EqOn c d (Icc a b)) :
    HorizontalPiece F ω d a b := by
  letI := F.topology
  refine ⟨smoothOnInterval_congr F.bundle.totalManifold c d hc.1 heq.symm, ?_⟩
  intro t ht
  obtain ⟨w, ⟨hcont, e, he, hp, hder⟩, hw⟩ := hc.2 t ht
  have hpoint : c t = d t := heq ht
  have hp' : d t ∈ e.source := hpoint ▸ hp
  have hnear : c =ᶠ[𝓝[Icc a b] t] d := heq.eventuallyEq_nhdsWithin
  refine ⟨cast (congrArg (TangentSpace F.bundle.totalManifold) hpoint) w,
    ⟨hcont.congr_of_eventuallyEq_of_mem hnear.symm ht, e, he, hp', ?_⟩, ?_⟩
  · rw [P202.Geometry.PiecewiseCurves.fiberCoordinates_cast e he (c t) (d t) hp hp' hpoint]
    exact hder.congr_of_eventuallyEq_of_mem (hnear.fun_comp (fun q => (e q).val)).symm ht
  · exact horizontal_mem_cast F ω hpoint w hw

open SmoothManifolds.PathIntegration.Subdivision
  (append append_point_left append_point_right point_mem)

private theorem horizontalPieces_concat {a b c : ℝ} {α β : ℝ → P}
    (hαβ : α b = β b) (s : Subdivision a b) (t : Subdivision b c)
    (hα : ∀ i < s.count, HorizontalPiece F ω α (s.point i) (s.point (i+1)))
    (hβ : ∀ i < t.count, HorizontalPiece F ω β (t.point i) (t.point (i+1))) :
    ∀ i < (append s t).count,
      HorizontalPiece F ω (concatenate α β b) ((append s t).point i)
        ((append s t).point (i+1)) := by
  letI := F.topology
  intro i hi
  change i < s.count + t.count at hi
  by_cases h : i < s.count
  · rw [append_point_left s t h.le, append_point_left s t (i := i+1) h]
    exact horizontalPiece_congr (hα i h)
      ((concatenate_eq_left α β (SmoothManifolds.PathIntegration.Subdivision.le s)).symm.mono
        (Icc_subset_Icc (point_mem s h.le).1 (point_mem s h).2))
  · have hir : i - s.count < t.count := by omega
    rw [append_point_right s t (i := i) (by omega),
        append_point_right s t (i := i+1) (by omega),
        show i+1-s.count = i-s.count+1 by omega]
    exact horizontalPiece_congr (hβ _ hir)
      ((concatenate_eq_right α β hαβ).symm.mono
        (Icc_subset_Icc (point_mem t hir.le).1 (point_mem t hir).2))

private theorem word_horizontalTrace (X : CoordinateLiftFamily F ω) (p : P)
    (a : ℝ) (w : Word (ℕ × Fin n)) :
    letI := F.topology
    admissible X.field w p →
    ∃ (b : ℝ) (d : Subdivision a b) (c : ℝ → P),
      c a = p ∧ c b = endpoint X.field w p ∧
      ∀ i < d.count, HorizontalPiece F ω c (d.point i) (d.point (i+1)) := by
  letI := F.topology
  induction w generalizing p a with
  | nil =>
    intro _
    let d : Subdivision a a := ⟨0, fun _ => a, rfl, rfl, by
      intro i hi j hj h
      exact (not_lt_of_ge (Nat.zero_le i) (h.trans_le hj.2)).elim⟩
    exact ⟨a, d, fun _ => p, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | cons x w ih =>
    rcases x with ⟨i, τ⟩
    rintro ⟨hdom, hrest⟩
    let α := fun t => flowValue (X.field i) ((t - a) * τ) p
    obtain ⟨hαa, hαb, hα⟩ := word_letter_horizontal X i p a τ hdom
    let d : Subdivision a (a+1) :=
      ⟨1, fun j => a + j, by simp, by simp, by
        intro i _ j _ hij
        exact (add_lt_add_iff_left a).mpr (Nat.cast_lt.mpr hij)⟩
    obtain ⟨b, e, β, hβa, hβb, hβ⟩ := ih (flowValue (X.field i) τ p) (a+1) hrest
    have hjoin : α (a+1) = β (a+1) := hαb.trans hβa.symm
    have h₁ : ∀ j < d.count, HorizontalPiece F ω α (d.point j) (d.point (j+1)) := by
      intro j hj
      have hj' : j = 0 := Nat.lt_one_iff.mp hj
      subst j
      have hp : HorizontalPiece F ω α a (a+1) := hα
      simpa only [d, Nat.cast_zero, Nat.cast_one, add_zero, zero_add] using hp
    refine ⟨b, append d e, concatenate α β (a+1), ?_, ?_,
      horizontalPieces_concat hjoin d e h₁ hβ⟩
    · exact ((concatenate_eq_left α β (by linarith)) (left_mem_Icc.mpr (by linarith))).trans hαa
    · exact ((concatenate_eq_right α β hjoin)
        (right_mem_Icc.mpr (SmoothManifolds.PathIntegration.Subdivision.le e))).trans hβb

/-- Every admissible generating word is traversed by a piecewise smooth
horizontal path. Each flow time may be negative or zero. -/
theorem horizontal_reachable_of_mem_orbit (X : CoordinateLiftFamily F ω) (u₀ q : P) :
    letI := F.topology
    q ∈ orbit X.field u₀ →
    ∃ (a b : ℝ) (hab : a ≤ b) (d : Subdivision a b) (c : Icc a b → P),
      HorizontalOn F ω hab d c ∧ c ⟨a, left_mem_Icc.mpr hab⟩ = u₀ ∧
        c ⟨b, right_mem_Icc.mpr hab⟩ = q := by
  letI := F.topology
  rintro ⟨w, hw, rfl⟩
  obtain ⟨b, d, c, h0, hb, hpieces⟩ := word_horizontalTrace X u₀ 0 w hw
  have hab := SmoothManifolds.PathIntegration.Subdivision.le d
  let f (t : Icc 0 b) := c t.val
  refine ⟨0, b, hab, d, f, ⟨?_, ?_⟩, h0, hb⟩
  · exact (continuousOn_of_smoothPieces F.bundle.totalManifold c d
      (fun i hi => (hpieces i hi).1)).domRestrict
  · intro i hi
    have hEq : EqOn c (IccExtend hab f) (Icc 0 b) := fun t ht =>
      (IccExtend_val hab f ⟨t, ht⟩).symm
    exact horizontalPiece_congr (hpieces i hi)
      (hEq.mono (Icc_subset_Icc (point_mem d hi.le).1 (point_mem d hi).2))

end HorizontalTraces

section OrbitContinuation

variable {m : ℕ} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold m .euclidean N} {κ : Type v}

theorem orbit_eq_of_mem (Y : κ → LocalField T) {p q : N}
    (h : q ∈ orbit Y p) : orbit Y q = orbit Y p := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨hi, he⟩ := reverse_endpoint Y w hw
  ext z
  constructor
  · rintro ⟨v, hv, hvz⟩
    exact ⟨w ++ v, (admissible_append Y w v p).mpr ⟨hw, hv⟩,
      (endpoint_append Y w v p).trans hvz⟩
  · rintro ⟨v, hv, hvz⟩
    refine ⟨inverseWord w ++ v, (admissible_append Y _ _ _).mpr ⟨hi, ?_⟩, ?_⟩
    · rw [he]
      exact hv
    · exact (endpoint_append Y _ _ _).trans
        ((congrArg (endpoint Y v) he).trans hvz)

/-- Once a curve remains in the orbit of each of its points on a
neighborhood of that time, the orbit is constant on the whole connected
parameter space. This uses the neighborhoods at the endpoint times too. -/
theorem orbit_of_locally_in_orbit {J : Type*} [TopologicalSpace J] [PreconnectedSpace J]
    (Y : κ → LocalField T) (c : J → N) (s : J)
    (h : ∀ t, ∀ᶠ z in 𝓝 t, c z ∈ orbit Y (c t)) :
    ∀ t, c t ∈ orbit Y (c s) := by
  let U := {t | c t ∈ orbit Y (c s)}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun z hz => by
      rwa [← orbit_eq_of_mem Y ht]
  have hUc : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun t ht =>
    (h t).mono fun z hz hzU =>
      ht (show c t ∈ orbit Y (c s) by
        rw [← orbit_eq_of_mem Y hzU, orbit_eq_of_mem Y hz]
        exact ⟨[], trivial, rfl⟩)
  have hs : s ∈ U := ⟨[], trivial, rfl⟩
  have hclosed : IsClosed U := isOpen_compl_iff.mp hUc
  have hall := IsClopen.eq_univ ⟨hclosed, hU⟩ ⟨s, hs⟩
  intro t
  change t ∈ U
  rw [hall]
  exact mem_univ _

end OrbitContinuation

section TransverseEquation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The zero transverse coordinate persists both forwards and backwards.
The state-dependent right-hand side may depend on time through the
longitudinal coordinates of the given curve. -/
theorem zero_transverse_coordinate {a b s : ℝ} {z : ℝ → V}
    {f : ℝ → V → V} {U : ℝ → Set V} {K : NNReal}
    (hs : s ∈ Icc a b) (hz : z s = 0)
    (hc : ContinuousOn z (Icc a b))
    (hlip : ∀ t ∈ Icc a b, LipschitzOnWith K (f t) (U t))
    (hzero : ∀ t ∈ Icc a b, (0 : V) ∈ U t ∧ f t 0 = 0)
    (hderiv : ∀ t ∈ Icc a b, z t ∈ U t ∧
      HasDerivWithinAt z (f t (z t)) (Icc a b) t) :
    EqOn z (fun _ => 0) (Icc a b) := by
  have hr (t : ℝ) (ht : t ∈ Ico s b) :
      HasDerivWithinAt z (f t (z t)) (Ici t) t := by
    have ht' : t ∈ Ico a b := ⟨hs.1.trans ht.1, ht.2⟩
    have he : Icc a b =ᶠ[𝓝 t] Ici a := by
      filter_upwards [Iio_mem_nhds ht'.2] with y hy
      simp [le_of_lt (mem_Iio.mp hy)]
    exact ((hderiv t ⟨ht'.1, ht'.2.le⟩).2.congr_set he).mono
      (Ici_subset_Ici.mpr ht'.1)
  have hl (t : ℝ) (ht : t ∈ Ioc a s) :
      HasDerivWithinAt z (f t (z t)) (Iic t) t := by
    have ht' : t ∈ Ioc a b := ⟨ht.1, ht.2.trans hs.2⟩
    have he : Icc a b =ᶠ[𝓝 t] Iic b := by
      filter_upwards [Ioi_mem_nhds ht'.1] with y hy
      simp [le_of_lt (mem_Ioi.mp hy)]
    exact ((hderiv t ⟨ht'.1.le, ht'.2⟩).2.congr_set he).mono
      (Iic_subset_Iic.mpr ht'.2)
  have zeroDeriv {t : ℝ} (ht : t ∈ Icc a b) (D : Set ℝ) :
      HasDerivWithinAt (fun _ => (0 : V)) (f t 0) D t :=
    (hzero t ht).2.symm ▸ (hasDerivAt_const (x := t) (c := (0 : V))).hasDerivWithinAt
  intro t ht
  rcases le_total s t with hst | hts
  · have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
    have hm {w : ℝ} (hw : w ∈ Ico s b) : w ∈ Icc a b := hsub (Ico_subset_Icc_self hw)
    exact ODE_solution_unique_of_mem_Icc_right
      (fun w hw => hlip w (hm hw)) (hc.mono hsub) hr
      (fun w hw => (hderiv w (hm hw)).1) continuousOn_const
      (fun w hw => zeroDeriv (hm hw) _) (fun w hw => (hzero w (hm hw)).1)
      hz ⟨hst, ht.2⟩
  · have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
    have hm {w : ℝ} (hw : w ∈ Ioc a s) : w ∈ Icc a b := hsub (Ioc_subset_Icc_self hw)
    exact ODE_solution_unique_of_mem_Icc_left
      (fun w hw => hlip w (hm hw)) (hc.mono hsub) hl
      (fun w hw => (hderiv w (hm hw)).1) continuousOn_const
      (fun w hw => zeroDeriv (hm hw) _) (fun w hw => (hzero w (hm hw)).1)
      hz ⟨ht.1, hts⟩

/-- A local version of the zero-section argument. Smooth dependence of
the right-hand side near the initial point yields a Lipschitz constant
valid on both sides of the marked time. -/
theorem zero_transverse_coordinate_locally {a b s : ℝ} {z : ℝ → V}
    {f : ℝ × V → V} (hs : s ∈ Icc a b) (hz : z s = 0)
    (hc : ∀ᶠ t in 𝓝[Icc a b] s, ContinuousWithinAt z (Icc a b) t)
    (hf : ContDiffAt ℝ 1 f (s, 0))
    (hzero : ∀ᶠ t in 𝓝[Icc a b] s, f (t, 0) = 0)
    (hderiv : ∀ᶠ t in 𝓝[Icc a b] s, HasDerivWithinAt z (f (t, z t)) (Icc a b) t) :
    ∀ᶠ t in 𝓝[Icc a b] s, z t = 0 := by
  obtain ⟨K, W, hW, hLip⟩ := hf.exists_lipschitzOnWith
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hW
  have hzB : ∀ᶠ t in 𝓝[Icc a b] s, z t ∈ B := by
    have h := hc.self_of_nhdsWithin hs
    rw [ContinuousWithinAt, hz] at h
    exact h.eventually hB
  have hsA : ∀ᶠ t in 𝓝[Icc a b] s, t ∈ A :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hA
  have he := hsA.and (hzB.and (hzero.and (hderiv.and hc)))
  have he' := eventually_nhdsWithin_iff.mp he
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp he'
  let l := max a (s - δ / 2)
  let r := min b (s + δ / 2)
  have hsr : s ∈ Icc l r := by
    exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have hsub : Icc l r ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hgood (t : ℝ) (ht : t ∈ Icc l r) : t ∈ A ∧ z t ∈ B ∧
      f (t, 0) = 0 ∧ HasDerivWithinAt z (f (t, z t)) (Icc a b) t ∧
      ContinuousWithinAt z (Icc a b) t := by
    apply hnear ?_ (hsub ht)
    have ht₁ := (le_max_right a (s - δ / 2)).trans ht.1
    have ht₂ := ht.2.trans (min_le_right b (s + δ / 2))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hzeroB : (0 : V) ∈ B := mem_of_mem_nhds hB
  have hloc : EqOn z (fun _ => 0) (Icc l r) :=
    zero_transverse_coordinate (f := fun t y => f (t, y)) (U := fun _ => B) hsr hz
      (fun t ht => (hgood t ht).2.2.2.2.mono hsub)
      (fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        simpa only [dist_prod_same_left] using
          hLip.dist_le_mul (x := (t, x)) (y := (t, y))
            (hAB ⟨(hgood t ht).1, hx⟩) (hAB ⟨(hgood t ht).1, hy⟩))
      (fun t ht => ⟨hzeroB, (hgood t ht).2.2.1⟩)
      (fun t ht => ⟨(hgood t ht).2.1, (hgood t ht).2.2.2.1.mono hsub⟩)
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨δ / 2, half_pos hδ, fun t ht htab => ?_⟩)
  rw [Real.dist_eq, abs_lt] at ht
  exact hloc ⟨max_le htab.1 (by linarith [ht.1]),
    le_min htab.2 (by linarith [ht.2])⟩

end TransverseEquation

section PlaqueGraph

variable {k m : ℕ}

/-- A smooth immersion is locally a graph over a linear projection.
The parameter inverse is defined on an open Euclidean neighborhood. -/
theorem localImmersion_graph {U : Set (Euclidean k)} (hU : IsOpen U)
    (f : Euclidean k → Euclidean m) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {a : Euclidean k} (ha : a ∈ U) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ (L : Euclidean m →L[ℝ] Euclidean k)
      (e : OpenPartialHomeomorph (Euclidean k) (Euclidean k)),
      a ∈ e.source ∧ e.source ⊆ U ∧
      (∀ x, e x = L (f x)) ∧ ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target := by
  let A := fderiv ℝ f a
  let L := A.toLinearMap.leftInverse.toContinuousLinearMap
  have hLA : L.comp A = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) v
  have hdf : HasFDerivAt f A a :=
    ((hf.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hLf := L.hasFDerivAt.comp a hdf
  rw [hLA] at hLf
  obtain ⟨e, he, hea, hsub, _, heinv⟩ :=
    D04.ConstantRank.exists_inverse_chart _ (by simp) U hU (L ∘ f)
      (L.contDiff.comp_contDiffOn hf) a ha (ContinuousLinearEquiv.refl ℝ _) hLf
  exact ⟨L, e, hea, hsub, he, heinv⟩

/-- The derivative of the graph residual annihilates the plaque tangent
space on the inverse chart's open source. -/
theorem graphResidual_derivative_eq_zero (f : Euclidean k → Euclidean m)
    (L : Euclidean m →L[ℝ] Euclidean k)
    (e : OpenPartialHomeomorph (Euclidean k) (Euclidean k))
    (he : ∀ x, e x = L (f x)) {a : Euclidean k} (ha : a ∈ e.source)
    (hf : DifferentiableAt ℝ f a)
    (hR : DifferentiableAt ℝ (fun y => y - f (e.symm (L y))) (f a))
    {w : Euclidean m} (hw : w ∈ LinearMap.range (fderiv ℝ f a).toLinearMap) :
    fderiv ℝ (fun y => y - f (e.symm (L y))) (f a) w = 0 := by
  let R (y : Euclidean m) := y - f (e.symm (L y))
  have hzero : R ∘ f =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [e.open_source.mem_nhds ha] with x hx
    change f x - f (e.symm (L (f x))) = 0
    rw [← he, e.left_inv hx, sub_self]
  have hD := (hR.hasFDerivAt.comp a hf.hasFDerivAt).congr_of_eventuallyEq hzero.symm
  have hL := hD.unique (hasFDerivAt_const (0 : Euclidean m) a)
  obtain ⟨v, rfl⟩ := hw
  exact congrArg (fun A : Euclidean k →L[ℝ] Euclidean m => A v) hL

/-- A curve solving a time-dependent ambient equation stays in the local
graph if the equation is tangent at the comparison points of the graph. -/
theorem curve_preserves_local_graph {a b s : ℝ} {x : ℝ → Euclidean m}
    (hs : s ∈ Icc a b) (hx : ∀ᶠ t in 𝓝[Icc a b] s, ContinuousWithinAt x (Icc a b) t)
    (x' : ℝ → Euclidean m) (hx' : ContDiffAt ℝ 1 x' s)
    (hxEq : x' =ᶠ[𝓝[Icc a b] s] x)
    (f : Euclidean k → Euclidean m) (L : Euclidean m →L[ℝ] Euclidean k)
    (e : OpenPartialHomeomorph (Euclidean k) (Euclidean k))
    (he : ∀ y, e y = L (f y))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f e.source)
    (hei : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    {p : Euclidean k} (hp : p ∈ e.source) (hxp : x s = f p)
    (v : ℝ × Euclidean m → Euclidean m) (hv : ContDiffAt ℝ 1 v (s, x s))
    (hder : ∀ᶠ t in 𝓝[Icc a b] s, HasDerivWithinAt x (v (t, x t)) (Icc a b) t)
    (htang : ∀ᶠ t in 𝓝[Icc a b] s, let y := e.symm (L (x t))
      v (t, f y) ∈ LinearMap.range (fderiv ℝ f y).toLinearMap) :
    ∀ᶠ t in 𝓝[Icc a b] s, e.symm (L (x t)) ∈ e.source ∧
      x t = f (e.symm (L (x t))) := by
  let K (y : Euclidean m) := f (e.symm (L y))
  let R (y : Euclidean m) := y - K y
  let D := L ⁻¹' e.target
  have hD : IsOpen D := e.open_target.preimage L.continuous
  have hK : ContDiffOn ℝ (⊤ : ℕ∞) K D :=
    hf.comp (hei.comp L.contDiff.contDiffOn (fun _ hy => hy))
      (fun _ hy => e.map_target hy)
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) R D := contDiffOn_id.sub hK
  have hD₀ : x s ∈ D := by
    change L (x s) ∈ e.target
    rw [hxp, ← he]
    exact e.map_source hp
  have hK₀ : K (x s) = x s := by
    change f (e.symm (L (x s))) = x s
    rw [hxp, ← he, e.left_inv hp]
  let W (z : ℝ × Euclidean m) := (z.1, K (x' z.1) + z.2)
  have hDx : ∀ᶠ t in 𝓝[Icc a b] s, x t ∈ D :=
    (hx.self_of_nhdsWithin hs).eventually (hD.mem_nhds hD₀)
  have hG : ∀ᶠ t in 𝓝[Icc a b] s, e.symm (L (x t)) ∈ e.source :=
    hDx.mono fun _ ht => e.map_target ht
  have hKx : ∀ᶠ t in 𝓝[Icc a b] s, K (x t) ∈ D := by
    filter_upwards [hG] with t ht
    change L (f (e.symm (L (x t)))) ∈ e.target
    rw [← he]
    exact e.map_source ht
  let F (z : ℝ × Euclidean m) := fderiv ℝ R (W z).2 (v (W z))
  have hzero : ∀ᶠ t in 𝓝[Icc a b] s, F (t, 0) = 0 := by
    filter_upwards [hG, hKx, htang, hxEq] with t ht ht' hvt heq
    change fderiv ℝ R (K (x' t) + 0) (v (t, K (x' t) + 0)) = 0
    simp only [heq, add_zero]
    exact graphResidual_derivative_eq_zero f L e he ht
      ((hf.contDiffAt (e.open_source.mem_nhds ht)).differentiableAt (by simp))
      ((hR.contDiffAt (hD.mem_nhds ht')).differentiableAt (by simp)) hvt
  have hEq : ∀ᶠ t in 𝓝[Icc a b] s, W (t, R (x t)) = (t, x t) := by
    filter_upwards [hxEq] with t ht
    change (t, K (x' t) + (x t - K (x t))) = (t, x t)
    rw [ht, add_sub_cancel]
  have hderR : ∀ᶠ t in 𝓝[Icc a b] s,
      HasDerivWithinAt (R ∘ x) (F (t, (R ∘ x) t)) (Icc a b) t := by
    filter_upwards [hDx, hder, hEq] with t ht hdt heq
    have h := ((hR.contDiffAt (hD.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    simpa only [F, Function.comp_apply, heq] using h.comp_hasDerivWithinAt t hdt
  have hRs : R (x s) = 0 := sub_eq_zero.mpr hK₀.symm
  have hcont : ∀ᶠ t in 𝓝[Icc a b] s, ContinuousWithinAt (R ∘ x) (Icc a b) t := by
    filter_upwards [hDx, hx] with t ht hxt
    exact ((hR.contDiffAt (hD.mem_nhds ht)).continuousAt).comp_continuousWithinAt hxt
  have hxEq₀ : x' s = x s := hxEq.eq_of_nhdsWithin hs
  have hWs : W (s, 0) = (s, x s) := by
    change (s, K (x' s) + 0) = (s, x s)
    rw [hxEq₀, hK₀, add_zero]
  have hW₀ : ContDiffAt ℝ 1 W (s, 0) := by
    have hK' : ContDiffAt ℝ 1 K (x' s) := by
      rw [hxEq₀]
      exact (hK.contDiffAt (hD.mem_nhds hD₀)).of_le (by simp)
    exact contDiffAt_fst.prodMk (((hK'.comp s hx').comp (s, 0) contDiffAt_fst).add
      contDiffAt_snd)
  have hFs : ContDiffAt ℝ 1 F (s, 0) := by
    have hDv : ContDiffAt ℝ 1 (fderiv ℝ R) (x s) :=
      (hR.contDiffAt (hD.mem_nhds hD₀)).fderiv_right (by simp)
    have hW₂ : ContDiffAt ℝ 1 (fun z => (W z).2) (s, 0) := hW₀.snd
    have hBase : ContDiffAt ℝ 1 v (W (s, 0)) := hWs.symm ▸ hv
    have hDR : ContDiffAt ℝ 1 (fderiv ℝ R) ((W (s, 0)).2) := by
      rwa [hWs]
    exact (hDR.comp (s, (0 : Euclidean m)) (f := fun z => (W z).2) hW₂).clm_apply (hBase.comp (s, (0 : Euclidean m)) (f := W) hW₀)
  have hz := zero_transverse_coordinate_locally hs hRs hcont hFs hzero hderR
  exact hG.and (hz.mono fun _ ht => sub_eq_zero.mp ht)

end PlaqueGraph

section LocalHorizontalEquation

open P202.MetricData (tangentStructure)
open P202.CurveConnectionData (HasVelocityWithinAt)
open SmoothManifolds.TangentData (curveParameterSet)
open SmoothManifolds.PathIntegration (sub_mapsTo_side)
open private curve_smooth_comp from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open Geo0702.Holonomy.OrbitPlaques (ambientFieldValue)

private theorem smoothOnInterval_chart_extension {m : ℕ} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m .euclidean N} {c : ℝ → N} {a b s : ℝ}
    (hc : SmoothOnInterval T c a b) (hab : a < b) (hs : s ∈ Icc a b)
    (d : ModelChart m .euclidean N) (hd : d ∈ T.smoothStructure.val)
    (hsd : c s ∈ d.source) :
    ∃ (U : Set ℝ) (x : ℝ → Euclidean m), IsOpen U ∧ s ∈ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) x U ∧
      x =ᶠ[𝓝[Icc a b] s] fun t => (d (c t)).val := by
  obtain ⟨U, hU, h0, G, hG, heq⟩ := (hc.2.2 s hs hab).2.2 d hd hsd
  let shift (t : ℝ) := t - s
  have hshift : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_id.sub contDiff_const
  have hsU : s ∈ shift ⁻¹' U := by simpa [shift] using h0
  refine ⟨shift ⁻¹' U, G ∘ shift, hU.preimage hshift.continuous, hsU,
    hG.comp hshift.contDiffOn (fun _ ht => ht), ?_⟩
  have ht : Tendsto shift (𝓝[Icc a b] s)
      (𝓝[curveParameterSet (sideAt a b s)] 0) := by
    have hcont := hshift.continuous.continuousWithinAt (x := s) (s := Icc a b)
    simpa only [shift, sub_self] using hcont.tendsto_nhdsWithin
      (fun t ht => sub_mapsTo_side hs ht)
  simpa only [shift, Function.comp_def, add_sub_cancel] using heq.symm.comp_tendsto ht


private theorem horizontal_coordinate_fields (X : CoordinateLiftFamily F ω)
    (i : ℕ) (p : P) :
    letI := F.topology
    ∀ d : ModelChart (n + dim r) .euclidean P,
    ∀ hd : d ∈ F.bundle.totalManifold.smoothStructure.val,
    ∀ _hp : p ∈ d.source, ∀ _hbase : F.bundle.proj p ∈ (X.charts i).source,
    ∃ V : Fin n → Euclidean (n + dim r) → Euclidean (n + dim r),
      (∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (V j) (d p).val) ∧
      ∀ᶠ q in 𝓝 p, ∃ hqd : q ∈ d.source, ∃ hqb : F.bundle.proj q ∈ (X.charts i).source,
        ∀ b : Euclidean n,
          let e := (tangentStructure S).fiberCoordinates.equiv (X.charts i) (X.charts_mem i)
            (F.bundle.proj q) hqb
          let D := (tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv d hd q hqd
          D ((ω.horizontalLift q (e.symm b)).val) = ∑ j, b j • V j (d q).val := by
  letI := F.topology
  intro d hd hp hbase
  let Y (j : Fin n) := X.field (i, j)
  have hpY (j : Fin n) : p ∈ (Y j).domain := by
    change p ∈ ((Y j).domain : Set P)
    rw [show ((Y j).domain : Set P) = _ from X.domain i j]
    exact hbase
  choose U V hU hpU hV he using
    (fun j => localField_coordinate_extension (Y j) ⟨p, hpY j⟩ d hd hp)
  refine ⟨V, fun j => (hV j).contDiffAt ((hU j).mem_nhds (hpU j)), ?_⟩
  have hb : ∀ᶠ q in 𝓝 p, F.bundle.proj q ∈ (X.charts i).source :=
    F.bundle.continuous_proj.continuousAt.preimage_mem_nhds ((X.charts i).open_source.mem_nhds hbase)
  filter_upwards [d.open_source.mem_nhds hp, hb, Filter.eventually_all.mpr he]
    with q hqd hqb hqV
  refine ⟨hqd, hqb, ?_⟩
  intro b
  let e := (tangentStructure S).fiberCoordinates.equiv (X.charts i) (X.charts_mem i)
    (F.bundle.proj q) hqb
  let D := (tangentStructure F.bundle.totalManifold).fiberCoordinates.equiv d hd q hqd
  let J : Euclidean n →ₗ[ℝ] Euclidean (n + dim r) :=
    D.toLinearMap.comp ((horizontalSpace F.bundle ω.connection q).subtype.comp
      ((ω.horizontalLift q).toLinearMap.comp e.symm.toLinearMap))
  change J b = _
  have hsum : (∑ j, b j • Pi.single j 1) = b := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr b
  calc
    J b = J (∑ j, b j • Pi.single j 1) := congrArg J hsum.symm
    _ = ∑ j, b j • V j (d q).val := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      congr 1
      obtain ⟨hqj, hqjd, hvj⟩ := hqV j
      let z : (Y j).domain := ⟨q, hqj⟩
      have hL : ambientFieldValue (Y j) z =
          (ω.horizontalLift q (e.symm (Pi.single j 1))).val :=
        X.lifts i j z e ((tangentStructure S).fiberCoordinates.isCoordinates
          (X.charts i) (X.charts_mem i) (F.bundle.proj q) hqb)
      exact (congrArg D hL).symm.trans hvj.symm

open Specs.Geo0702.Holonomy.OrbitPlaques (Plaque)

private theorem plaque_param_continuousAt_zero
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    {κ : Type v} {Y : κ → LocalField T} {p : N} {k : ℕ} (B : Plaque Y p k) :
    ContinuousAt (B.param Y) 0 := by
  apply ContinuousWithinAt.continuousAt _ (B.isOpen_domain.mem_nhds B.zero_mem)
  exact (continuousWithinAt_iff_continuousAt_domRestrict _ B.zero_mem).mpr
    B.embedded.continuous.continuousAt

/-- On either side of a time of a smooth horizontal piece the actual curve
has a smooth parameter in any centered orbit plaque at that time. -/
private theorem horizontalPiece_local_plaque (X : CoordinateLiftFamily F ω)
    {a b s : ℝ} {c : ℝ → P} (hc : HorizontalPiece F ω c a b) (hab : a < b)
    (hs : s ∈ Icc a b) {k : ℕ} :
    letI := F.topology
    ∀ (B₀ : Plaque X.field (c s) k),
    ∃ (U : Set ℝ) (y : ℝ → Euclidean k), IsOpen U ∧ s ∈ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) y U ∧ y s = 0 ∧
      ∀ᶠ t in 𝓝[Icc a b] s, y t ∈ B₀.domain ∧ c t = B₀.param X.field (y t) := by
  letI := F.topology
  intro B₀
  let T := F.bundle.totalManifold
  let d := B₀.chart
  have hd : d ∈ T.smoothStructure.val := B₀.chart_mem
  have hcen : B₀.param X.field 0 = c s := B₀.center
  have hds : c s ∈ d.source := hcen ▸ B₀.mapsTo_chart 0 B₀.zero_mem
  let x (t : ℝ) := (d (c t)).val
  let f (y : Euclidean k) := (d (B₀.param X.field y)).val
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f B₀.domain := B₀.smooth_coordinates
  obtain ⟨D₀, _, hdf, _⟩ := B₀.tangent_image 0 B₀.zero_mem
  obtain ⟨L₀, e, he₀, heSub, he, hei⟩ :=
    localImmersion_graph B₀.isOpen_domain f hf B₀.zero_mem hdf
  have hfd : f 0 = x s := congrArg (fun q => (d q).val) hcen
  have heT : L₀ (x s) ∈ e.target := by
    rw [← hfd, ← he]
    exact e.map_source he₀
  let y (t : ℝ) := e.symm (L₀ (x t))
  have hy₀ : y s = 0 := by
    change e.symm (L₀ (x s)) = 0
    rw [← hfd, ← he, e.left_inv he₀]
  have hxcont : ContinuousWithinAt x (Icc a b) s :=
    ((continuous_subtype_val.continuousAt.comp (d.continuousAt hds)).comp_continuousWithinAt
      (hc.1.2.1 s hs))
  have hycont : ContinuousWithinAt y (Icc a b) s :=
    (e.symm.continuousAt heT).comp_continuousWithinAt (f := fun t => L₀ (x t))
      (L₀.continuous.continuousAt.comp_continuousWithinAt (f := x) hxcont)
  obtain ⟨i, hi⟩ := X.covers (F.bundle.proj (c s))
  obtain ⟨V, hV, hVeq⟩ := horizontal_coordinate_fields X i (c s) d hd hds hi
  let β := X.charts i
  let cBase := F.bundle.proj ∘ c
  have hcBase : SmoothOnInterval S cBase a b :=
    ⟨hc.1.1, F.bundle.continuous_proj.comp_continuousOn hc.1.2.1,
      fun t ht hlt => curve_smooth_comp T S F.bundle.proj F.bundle.smooth_proj
        (c t) _ (fun w => c (t + w)) (hc.1.2.2 t ht hlt)⟩
  obtain ⟨W, bExt, hW, hsW, hbExt, hbEq⟩ :=
    smoothOnInterval_chart_extension hcBase hab hs β (X.charts_mem i) hi
  obtain ⟨Ux, xExt, hUx, hsUx, hxExt, hxEq⟩ := smoothOnInterval_chart_extension
    hc.1 hab hs d hd hds
  let b' : ℝ → Euclidean n := deriv bExt
  let v (z : ℝ × Euclidean (n + dim r)) := ∑ j : Fin n, b' z.1 j • V j z.2
  have hv : ContDiffAt ℝ 1 v (s, x s) := by
    have hb' : ContDiffAt ℝ 1 (deriv bExt) s :=
      (hbExt.deriv_of_isOpen hW (by simp)).contDiffAt (hW.mem_nhds hsW)
    apply ContDiffAt.sum
    intro j _
    have hcoef : ContDiffAt ℝ 1 (fun z : ℝ × Euclidean (n + dim r) => b' z.1 j)
        (s, x s) :=
      ((ContinuousLinearMap.proj j).contDiff.contDiffAt.comp s hb').comp (s, x s) contDiffAt_fst
    have hV' : ContDiffAt ℝ 1 (V j) (x s) := (hV j).of_le (by simp)
    exact hcoef.smul (hV'.comp (s, x s) (f := Prod.snd) contDiffAt_snd)
  have hnearW : ∀ᶠ t in 𝓝[Icc a b] s, t ∈ W :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hW.mem_nhds hsW)
  have hder : ∀ᶠ t in 𝓝[Icc a b] s, HasDerivWithinAt x (v (t, x t)) (Icc a b) t := by
    have hA := (hc.1.2.1 s hs).tendsto.eventually hVeq
    have hBeq : ∀ᶠ t in 𝓝[Icc a b] s,
        bExt =ᶠ[𝓝[Icc a b] t] fun t => (β (cBase t)).val :=
      eventually_eventually_nhdsWithin.mpr hbEq
    filter_upwards [hA, hBeq, hnearW, self_mem_nhdsWithin] with t htA htB htW ht
    obtain ⟨hqd, hqb, hsum⟩ := htA
    obtain ⟨w, hw, hwH⟩ := hc.2 t ht
    have hvelBase := P202.Geometry.GaussLemma.velocity_smooth_postcomposition F.bundle.proj
      F.bundle.smooth_proj ht hw
    have hbvel := P202.Geometry.CurveCovariantDerivative.velocity_coordinates hvelBase ht
      β (X.charts_mem i) hqb
    have hbExtDer := ((hbExt.contDiffAt (hW.mem_nhds htW)).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt (s := Icc a b)
    have htBeq : bExt =ᶠ[𝓝[Icc a b] t] fun t => (β (cBase t)).val := htB
    have hbDer := hbExtDer.congr_of_eventuallyEq htBeq.symm
      ((htBeq.eq_of_nhdsWithin ht).symm)
    have hcoef := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hbDer hbvel
    have hwCoord := P202.Geometry.CurveCovariantDerivative.velocity_coordinates hw ht d hd hqd
    let eB := (tangentStructure S).fiberCoordinates.equiv β (X.charts_mem i)
      (F.bundle.proj (c t)) hqb
    have hwLift : ω.horizontalLift (c t) (eB.symm (deriv bExt t)) = ⟨w, hwH⟩ := by
      change deriv bExt t = eB (projectionDifferential F (c t) w) at hcoef
      have hpProj : projectionDifferential F (c t) w =
          (ω.horizontalLift (c t)).symm ⟨w, hwH⟩ := by
        simpa only [LinearEquiv.apply_symm_apply] using
          ω.horizontalLift_projects (c t) ((ω.horizontalLift (c t)).symm ⟨w, hwH⟩)
      rw [hcoef, eB.symm_apply_apply, hpProj, LinearEquiv.apply_symm_apply]
    let D := (tangentStructure T).fiberCoordinates.equiv d hd (c t) hqd
    have hvEq : D ((ω.horizontalLift (c t) (eB.symm (deriv bExt t))).val) =
        v (t, x t) := hsum (deriv bExt t)
    have hD := congrArg (fun w : horizontalSpace F.bundle ω.connection (c t) => D w.val) hwLift
    have heq : D w = v (t, x t) := hD.symm.trans hvEq
    exact heq ▸ hwCoord
  have hyGood : ∀ᶠ t in 𝓝[Icc a b] s, y t ∈ e.source :=
    hycont.eventually (e.open_source.mem_nhds (hy₀.symm ▸ he₀))
  have hpcont := plaque_param_continuousAt_zero B₀
  have hparam : ContinuousWithinAt (fun t => B₀.param X.field (y t)) (Icc a b) s := by
    have hp' : ContinuousAt (B₀.param X.field) (y s) := hy₀.symm ▸ hpcont
    exact hp'.comp_continuousWithinAt hycont
  have htang : ∀ᶠ t in 𝓝[Icc a b] s,
      v (t, f (y t)) ∈ LinearMap.range (fderiv ℝ f (y t)).toLinearMap := by
    have hys : B₀.param X.field (y s) = c s := (congrArg (B₀.param X.field) hy₀).trans hcen
    have hpt := hparam.tendsto
    rw [hys] at hpt
    have hnear := hpt.eventually hVeq
    filter_upwards [hnear, hyGood] with t ht htY
    let q := B₀.param X.field (y t)
    obtain ⟨hqd, hqb, hsum⟩ := ht
    obtain ⟨D, hD, _, hRange⟩ := B₀.tangent_image (y t) (heSub htY)
    let D' := (tangentStructure T).fiberCoordinates.equiv d hd q hqd
    have hDD : D = D' := SmoothManifolds.TangentBundle.chartCoordinates_unique hD
      ((tangentStructure T).fiberCoordinates.isCoordinates d hd q hqd)
    change LinearMap.range (fderiv ℝ f (y t)).toLinearMap =
      Submodule.map D.toLinearMap (distribution X.field q) at hRange
    rw [hRange, hDD]
    let eB := (tangentStructure S).fiberCoordinates.equiv β (X.charts_mem i)
      (F.bundle.proj q) hqb
    let w := ω.horizontalLift q (eB.symm (deriv bExt t))
    have hw := horizontalSpace_le_distribution X q w.property
    exact ⟨w.val, hw, hsum (deriv bExt t)⟩
  have hnearD : ∀ᶠ t in 𝓝[Icc a b] s, c t ∈ d.source :=
    (hc.1.2.1 s hs).tendsto.eventually (d.open_source.mem_nhds hds)
  have hcx : ∀ᶠ t in 𝓝[Icc a b] s, ContinuousWithinAt x (Icc a b) t := by
    filter_upwards [hnearD, self_mem_nhdsWithin] with t htD ht
    exact (continuous_subtype_val.continuousAt.comp (d.continuousAt htD)).comp_continuousWithinAt
      (hc.1.2.1 t ht)
  have hlocal := curve_preserves_local_graph hs hcx xExt ((hxExt.contDiffAt (hUx.mem_nhds hsUx)).of_le (by simp))
    hxEq f L₀ e he (hf.mono heSub) hei he₀ hfd.symm v hv hder htang
  let yExt (t : ℝ) := e.symm (L₀ (xExt t))
  let U := Ux ∩ (fun t => L₀ (xExt t)) ⁻¹' e.target
  have hU : IsOpen U := (L₀.continuous.comp_continuousOn hxExt.continuousOn).isOpen_inter_preimage
    hUx e.open_target
  have hExt₀ : xExt s = x s := hxEq.eq_of_nhdsWithin hs
  have hsU : s ∈ U := ⟨hsUx, by change L₀ (xExt s) ∈ e.target; rwa [hExt₀]⟩
  have hys : yExt s = 0 := (congrArg (fun z => e.symm (L₀ z)) hExt₀).trans hy₀
  have hyExt : ContDiffOn ℝ (⊤ : ℕ∞) yExt U :=
    hei.comp (L₀.contDiff.comp_contDiffOn (hxExt.mono inter_subset_left)) (fun _ ht => ht.2)
  refine ⟨U, yExt, hU, hsU, hyExt, hys, ?_⟩
  have heq := hxEq.fun_comp (fun z => e.symm (L₀ z))
  filter_upwards [hlocal, hnearD, heq] with t ht htD htEq
  change yExt t = y t at htEq
  rw [htEq]
  have htDom := heSub ht.1
  refine ⟨htDom, d.injOn htD (B₀.mapsTo_chart _ htDom) (Subtype.ext ht.2)⟩

end LocalHorizontalEquation

section ImmersedPaths

open SmoothManifolds.PathIntegration (add_tendsto_interval continuousOn_of_smoothPieces)
open Specs.Geo0702.Holonomy.OrbitPlaques (Plaque)
open Geo0702.Holonomy.OrbitAtlas (orbit_atlas_exists)
open SmoothManifolds.PathIntegration.Subdivision (point_mem start_lt_end)

private theorem curveSmoothAt_of_chart_extension
    {m : ℕ} {N : Type u} [TopologicalSpace N] {T : SmoothManifold m .euclidean N}
    {c : ℝ → N} {a b s : ℝ} (hab : a < b) (hs : s ∈ Icc a b)
    (hc : ContinuousWithinAt c (Icc a b) s)
    (e : ModelChart m .euclidean N) (he : e ∈ T.smoothStructure.val) (hse : c s ∈ e.source)
    (U : Set ℝ) (y : ℝ → Euclidean m) (hU : IsOpen U) (hsU : s ∈ U)
    (hy : ContDiffOn ℝ (⊤ : ℕ∞) y U)
    (heq : (fun t => (e (c t)).val) =ᶠ[𝓝[Icc a b] s] y) :
    CurveSmoothAt T (c s) (sideAt a b s) (fun h => c (s + h)) := by
  have hside := add_tendsto_interval hab hs
  refine ⟨by simp, ?_, ?_⟩
  · have ht := hc.tendsto.comp hside
    simpa only [ContinuousWithinAt, Function.comp_def, add_zero] using ht
  · intro d hd hsd
    obtain ⟨V, hV, hsV, G, hG, hrep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
      (T.smoothStructure.property.1.2 e he d hd) hse hsd
    have h₀ : y s = (e (c s)).val := (heq.eq_of_nhdsWithin hs).symm
    let W := U ∩ y ⁻¹' V
    have hW : IsOpen W := hy.continuousOn.isOpen_inter_preimage hU hV
    have hsW : s ∈ W := ⟨hsU, by change y s ∈ V; rwa [h₀]⟩
    have hGy : ContDiffOn ℝ (⊤ : ℕ∞) (G ∘ y) W :=
      hG.comp (hy.mono inter_subset_left) (fun _ h => h.2)
    let shift (t : ℝ) := s + t
    have hshift : ContDiff ℝ (⊤ : ℕ∞) shift := contDiff_const.add contDiff_id
    refine ⟨shift ⁻¹' W, hW.preimage hshift.continuous, ?_,
      (G ∘ y) ∘ shift, hGy.comp hshift.contDiffOn (fun _ ht => ht), ?_⟩
    · simpa [shift] using hsW
    · have ht : (fun t => G (e (c t)).val) =ᶠ[𝓝[Icc a b] s]
          (fun t => (d (c t)).val) := hrep.comp_tendsto hc.tendsto
      exact (ht.symm.trans (heq.fun_comp G)).comp_tendsto hside

private theorem horizontalPiece_mem_orbit (X : CoordinateLiftFamily F ω)
    {a b : ℝ} {c : ℝ → P} (hc : HorizontalPiece F ω c a b) (hab : a < b) :
    letI := F.topology
    ∀ t ∈ Icc a b, c t ∈ orbit X.field (c a) := by
  letI := F.topology
  let c' (t : Icc a b) := c t.val
  letI : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp
    (convex_Icc a b).isPreconnected
  have hl (t : Icc a b) : ∀ᶠ s in 𝓝 t, c' s ∈ orbit X.field (c' t) := by
    obtain ⟨A⟩ := orbit_atlas_exists X.field (c' t)
    let tQ : ↥(orbit X.field (c' t)) := ⟨c' t, [], trivial, rfl⟩
    obtain ⟨B₀, _⟩ := A.centered_chart tQ
    obtain ⟨U, y, _, _, _, _, hloc⟩ := horizontalPiece_local_plaque X hc hab t.property B₀
    have ht : Tendsto (Subtype.val : Icc a b → ℝ) (𝓝 t) (𝓝[Icc a b] (t : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt, Eventually.of_forall Subtype.property⟩
    filter_upwards [ht.eventually hloc] with s hs
    exact ⟨_, B₀.isAdmissible _ hs.1, hs.2.symm⟩
  exact fun t ht => orbit_of_locally_in_orbit X.field c' ⟨a, left_mem_Icc.mpr hab.le⟩ hl ⟨t, ht⟩

/-- Residence on the intrinsic orbit follows by applying the local plaque
argument on each closed piece and continuing across the subdivision. -/
theorem horizontalOn_mem_orbit (X : CoordinateLiftFamily F ω)
    {a b : ℝ} (hab : a ≤ b) (d : Subdivision a b) (c : Icc a b → P)
    (hc : HorizontalOn F ω hab d c) (u₀ : P)
    (hstart : letI := F.topology; c ⟨a, left_mem_Icc.mpr hab⟩ ∈ orbit X.field u₀) :
    letI := F.topology
    ∀ t : Icc a b, c t ∈ orbit X.field u₀ := by
  letI := F.topology
  let f := IccExtend hab c
  have h₀ : f (d.point 0) ∈ orbit X.field u₀ := by
    rw [d.first]
    change IccExtend hab c (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ orbit X.field u₀
    rw [IccExtend_val]
    exact hstart
  have hh (i : ℕ) (hi : i ≤ d.count) :
      ∀ t ∈ Icc (d.point 0) (d.point i), f t ∈ orbit X.field u₀ := by
    induction i with
    | zero =>
      intro t ht
      rwa [le_antisymm ht.2 ht.1]
    | succ i ih =>
      have hi' : i < d.count := hi
      have hp := ih hi'.le (d.point i) (right_mem_Icc.mpr
        (SmoothManifolds.PathIntegration.Subdivision.point_le_point d (Nat.zero_le _) hi'.le
          (Nat.zero_le _)))
      intro t ht
      rw [← Icc_union_Icc_eq_Icc
        (SmoothManifolds.PathIntegration.Subdivision.point_le_point d (Nat.zero_le _) hi'.le
          (Nat.zero_le _))
        (start_lt_end d hi').le] at ht
      rcases ht with ht | ht
      · exact ih hi'.le t ht
      · have hloc := horizontalPiece_mem_orbit X (hc.2 i hi') (start_lt_end d hi') t ht
        exact (orbit_eq_of_mem X.field hp) ▸ hloc
  intro t
  have ht : t.val ∈ Icc (d.point 0) (d.point d.count) := by simpa only [d.first, d.last] using t.property
  exact (IccExtend_val hab c t) ▸ hh d.count le_rfl t.val ht

theorem horizontalEndpoints (X : CoordinateLiftFamily F ω) (u₀ : P) :
    HorizontalEndpoints X u₀ := by
  letI := F.topology
  intro q
  refine ⟨horizontal_reachable_of_mem_orbit X u₀ q, ?_⟩
  rintro ⟨a, b, hab, d, c, hc, hs, rfl⟩
  exact horizontalOn_mem_orbit X hab d c hc u₀
    (hs.symm ▸ (show u₀ ∈ orbit X.field u₀ from ⟨[], trivial, rfl⟩))
      ⟨b, right_mem_Icc.mpr hab⟩

/-- The lifted path is smooth on the original subdivision in the intrinsic
orbit atlas. Its local coordinates come from the recovered plaque parameters. -/
theorem liftsHorizontalPaths (X : CoordinateLiftFamily F ω) (u₀ : P)
    (D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) :
    LiftsHorizontalPaths X u₀ D := by
  letI := F.topology
  letI := D.topology
  intro a b hab d c hc hstart
  let Q := ↥(orbit X.field u₀)
  let cQ (t : Icc a b) : Q := ⟨c t, horizontalOn_mem_orbit X hab d c hc u₀ hstart t⟩
  let fQ := IccExtend hab cQ
  let f := IccExtend hab c
  have hval (t : ℝ) : (fQ t).val = f t := rfl
  have hpiece (i : ℕ) (hi : i < d.count) :
      SmoothOnInterval D.manifold fQ (d.point i) (d.point (i+1)) := by
    let l := d.point i
    let r := d.point (i+1)
    have hlr : l < r := start_lt_end d hi
    have hloc (s : ℝ) (hs : s ∈ Icc l r) :
        ContinuousWithinAt fQ (Icc l r) s ∧
          CurveSmoothAt D.manifold (fQ s) (sideAt l r s) (fun h => fQ (s+h)) := by
      obtain ⟨B₀, _⟩ := D.centered_chart (fQ s)
      obtain ⟨U, y, hU, hsU, hy, hy₀, heq⟩ :=
        horizontalPiece_local_plaque X (hc.2 i hi) hlr hs B₀
      obtain ⟨e, he, heT, heEq⟩ := D.plaque_chart (fQ s) B₀
      let pt (z : Euclidean (Module.finrank ℝ (distribution X.field u₀))) :
          ModelSpace (Module.finrank ℝ (distribution X.field u₀)) .euclidean :=
        ⟨z, mem_univ _⟩
      have hcomp : ∀ᶠ t in 𝓝[Icc l r] s, pt (y t) ∈ e.target ∧
          fQ t = e.symm (pt (y t)) := by
        filter_upwards [heq] with t ht
        have htarget : pt (y t) ∈ e.target := heT.symm ▸ ht.1
        refine ⟨htarget, Subtype.ext ?_⟩
        exact (hval t).trans (ht.2.trans (heEq _ htarget).symm)
      have hcomp₀ := hcomp.self_of_nhdsWithin hs
      have hqcont : ContinuousWithinAt fQ (Icc l r) s := by
        have hpt₀ : Continuous pt := continuous_id.subtype_mk _
        have hpt : ContinuousAt (fun t => pt (y t)) s :=
          hpt₀.continuousAt.comp (f := y) (hy.continuousOn.continuousAt (hU.mem_nhds hsU))
        have hce : ContinuousAt (fun t => e.symm (pt (y t))) s :=
          (e.symm.continuousAt hcomp₀.1).comp (f := fun t => pt (y t)) hpt
        exact hce.continuousWithinAt.congr_of_eventuallyEq_of_mem
          (hcomp.mono fun _ ht => ht.2) hs
      have hse : fQ s ∈ e.source := hcomp₀.2.symm ▸ e.map_target hcomp₀.1
      have heval : (fun t => (e (fQ t)).val) =ᶠ[𝓝[Icc l r] s] y := by
        filter_upwards [hcomp] with t ht
        rw [ht.2, e.right_inv ht.1]
      exact ⟨hqcont, curveSmoothAt_of_chart_extension hlr hs hqcont e he hse U y hU hsU hy heval⟩
    exact ⟨hlr.le, fun t ht => (hloc t ht).1, fun t ht _ => (hloc t ht).2⟩
  refine ⟨cQ, fun _ => rfl, ?_, hpiece⟩
  have hsmooth := continuousOn_of_smoothPieces D.manifold fQ d hpiece
  have hrestrict : (Icc a b).domRestrict fQ = cQ := funext (IccExtend_val hab cQ)
  rw [← hrestrict]
  exact hsmooth.domRestrict

end ImmersedPaths

section HolonomyFiber

open Specs.Geo0702.Core.TransportData (fiberCastValue basedTransportValue transportAtValue)
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open Specs.Geo0702.Core.OrthogonalGroup (CayleyGroupAtlas)
open Geo0702.Holonomy.HorizontalPaths (horizontalFrame_transport_on_own_subdivision horizontalPathLift)
open private curve_smooth_comp from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open private frame_ext from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private fiberEquiv fiberEquiv_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
open private chart_decompose from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open SmoothManifolds.PathIntegration (piecewiseSmoothOn_of_smoothPieces smoothOnInterval_congr)
open SmoothManifolds.PathIntegration.Subdivision (point_mem)

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCastValue_heq {p q : M} (h : p = q) (y : E p) :
    HEq (fiberCastValue h y) y := by cases h; rfl

omit [TopologicalSpace M] [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] in
private theorem fiberCastValue_eq_cast {p q : M} (h : p = q) (y : E p) :
    fiberCastValue h y = cast (congrArg E h) y := by cases h; rfl

private theorem act_frame_cast (u₀ : P) (k : ULift.{u} (O r)) :
    letI := F.topology
    let q := F.bundle.action.act u₀ k
    ∃ h : q.val.1 = u₀.val.1, ∀ z,
      fiberCastValue h (q.val.2.val z) = u₀.val.2.val ((k.down : Mat r) *ᵥ z) := by
  letI := F.topology
  let q := F.bundle.action.act u₀ k
  have h : q.val.1 = u₀.val.1 :=
    (F.projection q).symm.trans ((F.bundle.proj_act u₀ k).trans (F.projection u₀))
  exact ⟨h, fun z => (fiberCastValue_eq_cast h _).trans (F.action u₀ k z)⟩

private theorem projectionPath_smooth {a b : ℝ} (hab : a ≤ b) (d : Subdivision a b)
    (c : Icc a b → P) (h : HorizontalOn F ω hab d c) :
    PiecewiseSmoothOn S (IccExtend hab (fun t => (c t).val.1)) a b := by
  letI := F.topology
  apply piecewiseSmoothOn_of_smoothPieces S _ d
  intro i hi
  let f := IccExtend hab c
  have hsm := (h.2 i hi).1
  have hproj : SmoothOnInterval S (F.bundle.proj ∘ f) (d.point i) (d.point (i + 1)) :=
    ⟨hsm.1, F.bundle.continuous_proj.comp_continuousOn hsm.2.1, fun y hy hlt =>
      curve_smooth_comp F.bundle.totalManifold S F.bundle.proj F.bundle.smooth_proj
        (f y) _ (fun v => f (y + v)) (hsm.2.2 y hy hlt)⟩
  apply smoothOnInterval_congr S _ _ hproj
  intro t ht
  have htab : t ∈ Icc a b :=
    ⟨(point_mem d hi.le).1.trans ht.1, ht.2.trans (point_mem d hi).2⟩
  rw [IccExtend_val hab _ ⟨t, htab⟩]
  change (c ⟨t, htab⟩).val.1 = F.bundle.proj (IccExtend hab c t)
  rw [IccExtend_val hab c ⟨t, htab⟩]
  exact (F.projection _).symm

private theorem basedTransport_of_frameTrace {a b : ℝ}
    {p q : M} (γ : BasedPath S a b p q) (c : Icc a b → P)
    (hc : ∀ t, (c t).val.1 = γ.val t)
    (htransport : ∀ z,
      evalOver γ.val c hc ⟨b, right_mem_Icc.mpr γ.val.ordered⟩ z =
        transportAtValue C γ.val ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
          ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
          (evalOver γ.val c hc ⟨a, left_mem_Icc.mpr γ.val.ordered⟩ z)) :
    let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
    let t₁ : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
    let h₀ := (hc t₀).trans γ.property.1
    let h₁ := (hc t₁).trans γ.property.2
    ∀ z, basedTransportValue C γ (fiberCastValue h₀ ((c t₀).val.2.val z)) =
      fiberCastValue h₁ ((c t₁).val.2.val z) := by
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let t₁ : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
  change ∀ z : Euclidean r, basedTransportValue C γ
    (fiberCastValue ((hc t₀).trans γ.property.1) ((c t₀).val.2.val z)) =
    fiberCastValue ((hc t₁).trans γ.property.2) ((c t₁).val.2.val z)
  intro z
  have hcast {x y z : M} (h : x = y) (k : y = z) (w : E x) :
      fiberCastValue k (fiberCastValue h w) = fiberCastValue (h.trans k) w := by
    cases h
    cases k
    rfl
  have hinput : fiberCastValue γ.property.1.symm
      (fiberCastValue ((hc t₀).trans γ.property.1) ((c t₀).val.2.val z)) =
      evalOver γ.val c hc t₀ z :=
    hcast ((hc t₀).trans γ.property.1) γ.property.1.symm _
  have houtput : fiberCastValue γ.property.2 (evalOver γ.val c hc t₁ z) =
      fiberCastValue ((hc t₁).trans γ.property.2) ((c t₁).val.2.val z) :=
    hcast (hc t₁) γ.property.2 _
  have hex := congrArg (fun w => fiberCastValue γ.property.2
    (transportAtValue C γ.val t₀ t₁ w)) hinput
  exact hex.trans ((congrArg (fiberCastValue γ.property.2) (htransport z).symm).trans houtput)

private theorem frame_eq_of_common_base {x : M} {p q : P} (hp : p.val.1 = x) (hq : q.val.1 = x)
    (h : ∀ z, fiberCastValue hp (p.val.2.val z) = fiberCastValue hq (q.val.2.val z)) :
    p = q := by
  apply Subtype.ext
  exact frame_ext (hp.trans hq.symm) fun z =>
    (fiberCastValue_heq hp _).symm.trans ((heq_of_eq (h z)).trans (fiberCastValue_heq hq _))

private theorem frame_cast_congr {x : M} {p q : P} (h : p = q)
    (hp : p.val.1 = x) (hq : q.val.1 = x) (z : Euclidean r) :
    fiberCastValue hp (p.val.2.val z) = fiberCastValue hq (q.val.2.val z) := by
  subst q
  rfl

private theorem exists_act_eq_of_same_fiber (p q : P) :
    letI := F.topology
    F.bundle.proj p = F.bundle.proj q → ∃ k : ULift.{u} (O r), F.bundle.action.act p k = q := by
  letI := F.topology
  intro h
  obtain ⟨c, _, hp⟩ := F.bundle.covers (F.bundle.proj p)
  let p' : F.bundle.proj ⁻¹' c.baseSet := ⟨p, hp⟩
  have hq : F.bundle.proj q ∈ c.baseSet := h ▸ hp
  let q' : F.bundle.proj ⁻¹' c.baseSet := ⟨q, hq⟩
  let a := (c.trivialization p').2
  let b := (c.trivialization q').2
  have he : (c.trivialization p').1 = (c.trivialization q').1 := by
    apply Subtype.ext
    exact (c.over_base p').trans (h.trans (c.over_base q').symm)
  refine ⟨a⁻¹ * b, ?_⟩
  change F.bundle.action.act p'.val _ = q'.val
  rw [← chart_decompose c p']
  change F.bundle.action.act (F.bundle.action.act (PrincipalChart.section c
    (c.trivialization p').1) a) (a⁻¹ * b) = q'.val
  rw [F.bundle.action.act_mul _ a (a⁻¹ * b), mul_inv_cancel_left, he, chart_decompose c q']

private theorem form_fiberCastValue (g : SmoothFiberMetric B) {p q : M}
    (h : p = q) (x y : E p) :
    g.form q (fiberCastValue h x) (fiberCastValue h y) = g.form p x y := by
  cases h
  rfl

private def castMetricFrame (g : SmoothFiberMetric B) {p q : M} (h : p = q)
    (e : MetricFrame (r := r) (g.form p)) : MetricFrame (r := r) (g.form q) := by
  cases h
  exact e

private theorem castMetricFrame_apply (g : SmoothFiberMetric B) {p q : M} (h : p = q)
    (e : MetricFrame (r := r) (g.form p)) (z : Euclidean r) :
    (castMetricFrame g h e).val z = fiberCastValue h (e.val z) := by
  cases h
  rfl

/-- Once horizontal reachability is identified with the orbit, its vertical
fibre is exactly the conjugate of the transport-defined full holonomy. -/
theorem orbit_holonomyFiber [ConnectedSpace M] (X : CoordinateLiftFamily F ω)
    (u₀ : P) (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (A : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (hd : IsSmoothMap L A.manifold ULift.down) (hu : IsSmoothMap A.manifold L ULift.up)
    (hr : HorizontalEndpoints X u₀) : HolonomyFiber X u₀ hC := by
  letI := F.topology
  let p := u₀.val.1
  have hA := Geo0702.Holonomy.FrameConnectionForm.cayleyLiftedMatrix_smoothAt A hd
  ext q
  constructor
  · rintro ⟨hQ, hq⟩
    have hfb : q.val.1 = p := (F.projection q).symm.trans hq
    obtain ⟨k, hk⟩ := exists_act_eq_of_same_fiber u₀ q ((F.projection u₀).trans hq.symm)
    obtain ⟨a, b, hab, d, c, hc, hs, ht⟩ := (hr q).mp hQ
    let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
    let t₁ : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
    let γ₀ : PiecewiseSmoothPath S a b :=
      ⟨hab, fun t => (c t).val.1, projectionPath_smooth hab d c hc⟩
    let γ : BasedLoop S a b p :=
      ⟨γ₀, congrArg (fun w : P => w.val.1) hs,
        (congrArg (fun w : P => w.val.1) ht).trans hfb⟩
    have hcurve (t : Icc a b) : (c t).val.1 = γ₀ t := rfl
    have htval := basedTransport_of_frameTrace γ c hcurve
      (horizontalFrame_transport_on_own_subdivision F hA ω γ₀ d c hcurve hc t₀ t₁)
    obtain ⟨hkbase, hkval⟩ := act_frame_cast (F := F) u₀ k
    have htvals (z : Euclidean r) : basedTransportValue C γ (u₀.val.2.val z) =
        fiberCastValue hfb (q.val.2.val z) := by
      exact (congrArg (basedTransportValue C γ)
        (frame_cast_congr hs ((hcurve t₀).trans γ.property.1) rfl z)).symm.trans
        ((htval z).trans (frame_cast_congr ht ((hcurve t₁).trans γ.property.2) hfb z))
    let T := (u₀.val.2.val.symm.trans q.val.2.val).trans (fiberEquiv hfb)
    have hT : T ∈ fiberOrthogonalGroupValue (g.form p) := by
      intro x y
      change g.form p (fiberEquiv hfb (q.val.2.val (u₀.val.2.val.symm x)))
        (fiberEquiv hfb (q.val.2.val (u₀.val.2.val.symm y))) = g.form p x y
      rw [fiberEquiv_apply, fiberEquiv_apply]
      change g.form p (fiberCastValue hfb (q.val.2.val (u₀.val.2.val.symm x)))
        (fiberCastValue hfb (q.val.2.val (u₀.val.2.val.symm y))) = _
      rw [form_fiberCastValue, q.val.2.property]
      rw [← u₀.val.2.property, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine ⟨k, hk, ⟨T, hT⟩, ⟨a, b, γ, fun x => ?_⟩, fun z => ?_⟩
    · have hx := htvals (u₀.val.2.val.symm x)
      rw [LinearEquiv.apply_symm_apply] at hx
      change fiberEquiv hfb (q.val.2.val (u₀.val.2.val.symm x)) = _
      rw [fiberEquiv_apply]
      exact hx.symm
    · change fiberEquiv hfb (q.val.2.val (u₀.val.2.val.symm (u₀.val.2.val z))) = _
      rw [LinearEquiv.symm_apply_apply, fiberEquiv_apply]
      change fiberCastValue hfb (q.val.2.val z) = _
      exact (frame_cast_congr hk hkbase hfb z).symm.trans (hkval z)
  · rintro ⟨k, rfl, T, ⟨a, b, γ, hT⟩, hk⟩
    let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
    let t₁ : Icc a b := ⟨b, right_mem_Icc.mpr γ.val.ordered⟩
    let e := castMetricFrame g γ.property.1.symm u₀.val.2
    have heval (z : Euclidean r) : e.val z =
        fiberCastValue γ.property.1.symm (u₀.val.2.val z) :=
      castMetricFrame_apply g γ.property.1.symm u₀.val.2 z
    obtain ⟨d, hds⟩ := γ.val.piecewiseSmooth.2.2
    obtain ⟨c, hc, hp, hvals, _⟩ := horizontalPathLift g C A F ω hd hu hC γ.val d hds t₀ e
    have hs : c t₀ = u₀ := by
      refine frame_eq_of_common_base (hp t₀) γ.property.1.symm (fun z => ?_)
      change evalOver γ.val c hp t₀ z = _
      exact (hvals t₀ z).trans ((parallelTransportAt_self C γ.val t₀ (e.val z)).trans (heval z))
    obtain ⟨hkbase, hkval⟩ := act_frame_cast (F := F) u₀ k
    have ht : c t₁ = F.bundle.action.act u₀ k := by
      refine frame_eq_of_common_base ((hp t₁).trans γ.property.2) hkbase (fun z => ?_)
      have hcst {x y z : M} (h : x = y) (k : y = z) (w : E x) :
          fiberCastValue (h.trans k) w = fiberCastValue k (fiberCastValue h w) := by
        cases h
        cases k
        rfl
      refine (hcst (hp t₁) γ.property.2 _).trans ?_
      change fiberCastValue γ.property.2 (evalOver γ.val c hp t₁ z) = _
      exact (congrArg (fiberCastValue γ.property.2) ((hvals t₁ z).trans
        (congrArg (transportAtValue C γ.val t₀ t₁) (heval z)))).trans
        ((hT (u₀.val.2.val z)).symm.trans ((hk z).trans (hkval z).symm))
    exact ⟨(hr _).mpr ⟨a, b, γ.val.ordered, d, c, hc, hs, ht⟩,
      (F.bundle.proj_act u₀ k).trans (F.projection u₀)⟩

end HolonomyFiber

section Projection

open Specs.Geo0702.Core.OrthogonalGroup (CayleyGroupAtlas)
open Geo0702.Holonomy.HorizontalPaths (horizontalPathLift exists_orthogonalFrameConnection)
open SmoothManifolds.PathIntegration (piecewiseSmoothOn_of_smoothPieces)

private theorem local_smooth_join (S : SmoothManifold n .euclidean M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, Nonempty (BasedPath S 0 1 x y) := by
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p
  let pt (z : Euclidean n) : ModelSpace n .euclidean := ⟨z, mem_univ z⟩
  have hpt : Continuous pt := continuous_id.subtype_mk _
  have hpT : pt (d p).val ∈ d.target := d.map_source hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hpt.continuousAt.preimage_mem_nhds (d.open_target.mem_nhds hpT))
  let U := d.source ∩ (fun x => (d x).val) ⁻¹' Metric.ball (d p).val δ
  have hcont : ContinuousOn (fun x => (d x).val) d.source :=
    continuous_subtype_val.comp_continuousOn d.continuousOn
  have hU : IsOpen U := hcont.isOpen_inter_preimage d.open_source Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hp, Metric.mem_ball_self hδ⟩
  refine ⟨U, hU, hpU, ?_⟩
  intro x hx y hy
  let g₀ (t : ℝ) : Euclidean n := (1 - t) • (d x).val + t • (d y).val
  have hg₀ : ContDiff ℝ (⊤ : ℕ∞) g₀ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hgBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g₀ t ∈ Metric.ball (d p).val δ := by
    simpa only [g₀, AffineMap.lineMap_apply_module] using
      (convex_ball _ _).lineMap_mem hx.2 hy.2 ht
  let c (t : ℝ) := d.symm (pt (g₀ t))
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : pt (g₀ t) ∈ d.target :=
    hball (hgBall t ht)
  have hcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (d (c t)).val = g₀ t := congrArg Subtype.val (d.right_inv (htarget t ht))
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt c t :=
    (d.symm.continuousAt (htarget t ht)).comp (f := fun t => pt (g₀ t))
      (hpt.comp hg₀.continuous).continuousAt
  have hsm : SmoothOnInterval S c 0 1 := by
    refine ⟨zero_le_one, fun t ht => (hc t ht).continuousWithinAt, fun t ht _ => ?_⟩
    exact curveSmoothAt_of_chart_extension zero_lt_one ht ((hc t ht).continuousWithinAt)
      d hd (d.map_target (htarget t ht)) univ g₀ isOpen_univ (mem_univ _)
      hg₀.contDiffOn ((show EqOn (fun z => (d (c z)).val) g₀ (Icc 0 1) from hcoord).eventuallyEq_nhdsWithin)
  let d₁ : Subdivision 0 1 := ⟨1, fun j => j, by simp, by simp, by
    intro i _ j _ hij
    exact Nat.cast_lt.mpr hij⟩
  have hs : PiecewiseSmoothOn S c 0 1 := piecewiseSmoothOn_of_smoothPieces S c d₁ (by
    intro i hi
    have h0 : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    simpa only [d₁, zero_add, Nat.cast_zero, Nat.cast_one] using hsm)
  let γ : PiecewiseSmoothPath S 0 1 :=
    ⟨zero_le_one, fun t => c t.val, Geo0702.piecewiseSmoothOn_congr
      hs (fun t ht => IccExtend_val zero_le_one (fun t : Icc (0 : ℝ) 1 => c t.val) ⟨t, ht⟩)⟩
  refine ⟨⟨γ, ?_, ?_⟩⟩
  · change d.symm (pt (g₀ 0)) = x
    rw [show g₀ 0 = (d x).val by simp [g₀]]
    exact d.left_inv hx.1
  · change d.symm (pt (g₀ 1)) = y
    rw [show g₀ 1 = (d y).val by simp [g₀]]
    exact d.left_inv hy.1

private theorem exists_smooth_basedPath [ConnectedSpace M] (S : SmoothManifold n .euclidean M)
    (p q : M) : Nonempty (BasedPath S 0 1 p q) := by
  let U := {x : M | Nonempty (BasedPath S 0 1 p x)}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨W, hW, hxW, hjoin⟩ := local_smooth_join S x
    obtain ⟨γ⟩ := hx
    exact mem_of_superset (hW.mem_nhds hxW) fun y hy => by
      obtain ⟨η⟩ := hjoin x hxW y hy
      exact ⟨γ.concat η⟩
  have hUc : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun x hx => by
    obtain ⟨W, hW, hxW, hjoin⟩ := local_smooth_join S x
    exact mem_of_superset (hW.mem_nhds hxW) fun y hy hyU => by
      obtain ⟨γ⟩ := hyU
      obtain ⟨η⟩ := hjoin y hy x hxW
      exact hx ⟨γ.concat η⟩
  have hp : p ∈ U := ⟨BasedPath.constant S p zero_le_one⟩
  have hclosed : IsClosed U := isOpen_compl_iff.mp hUc
  have hall := IsClopen.eq_univ ⟨hclosed, hU⟩ ⟨p, hp⟩
  have hq : q ∈ U := hall.symm ▸ mem_univ q
  exact hq

theorem orbitProjection_surjective [ConnectedSpace M] (X : CoordinateLiftFamily F ω)
    (u₀ : P) (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (A : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ))
    (hd : IsSmoothMap L A.manifold ULift.down) (hu : IsSmoothMap A.manifold L ULift.up) :
    letI := F.topology
    Function.Surjective (fun q : ↥(orbit X.field u₀) => F.bundle.proj q.val) := by
  letI := F.topology
  intro x
  obtain ⟨γ⟩ := exists_smooth_basedPath S u₀.val.1 x
  let s : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let t : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let e := castMetricFrame g γ.property.1.symm u₀.val.2
  obtain ⟨d, hds⟩ := γ.val.piecewiseSmooth.2.2
  obtain ⟨c, hc, hbase, hval, _⟩ := horizontalPathLift g C A F ω hd hu hC γ.val d hds s e
  have hs : c s = u₀ := by
    refine frame_eq_of_common_base (hbase s) γ.property.1.symm (fun z => ?_)
    exact (hval s z).trans ((parallelTransportAt_self C γ.val s (e.val z)).trans
      (castMetricFrame_apply g γ.property.1.symm u₀.val.2 z))
  have hr : c t ∈ orbit X.field u₀ := (horizontalEndpoints X u₀ (c t)).mpr
    ⟨0, 1, γ.val.ordered, d, c, hc, hs, rfl⟩
  exact ⟨⟨c t, hr⟩, (F.projection (c t)).trans ((hbase t).trans γ.property.2)⟩

end Projection

/-- The accessible part of D01.03 for every initial orthonormal frame. -/
theorem accessibleLeafExists : AccessibleLeafExists.{u,v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC
  obtain ⟨L, H, F, hd, hu, ⟨conn⟩⟩ := Geo0702.Holonomy.HorizontalPaths.exists_orthogonalFrameConnection g C hC
  obtain ⟨X⟩ := coordinateLiftFamily_exists F conn
  letI := F.topology
  refine ⟨L, H, F, conn, X, ?_⟩
  intro u₀
  obtain ⟨D⟩ := Geo0702.Holonomy.OrbitAtlas.orbit_atlas_exists X.field u₀
  let A := Geo0702.OrthogonalGroup.orthogonalAtlas r
  obtain ⟨hp, hdp⟩ := orbitProjection_differential_surjective X u₀ D
  refine ⟨D, liftsHorizontalPaths X u₀ D, horizontalEndpoints X u₀,
    ⟨hp, orbitProjection_surjective X u₀ hC A hd hu, hdp⟩, ?_⟩
  exact orbit_holonomyFiber X u₀ hC A hd hu (horizontalEndpoints X u₀)

end Geo0702.Holonomy.Accessible

