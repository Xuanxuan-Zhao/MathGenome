import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.AmbroseSinger
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitMinimality
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.NoncompactTopDegree
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureSpan
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.SigmaCompact
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureDistribution
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.HolonomyLieGroups
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000
noncomputable section

namespace Geo0702.Holonomy.AmbroseSinger

open Set Bundle Topology
open SmoothManifolds (differential differential_spec differential_exists differential_comp
  manifoldContDiff_comp)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.LieBracketData SmoothManifolds.BundleOperationsData
  SmoothManifolds.DistributionData
open P202.ConnectionData Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.VerticalAlgebra Specs.Geo0702.Holonomy.CurvatureDistribution
  Specs.Geo0702.Holonomy.HolonomyLieGroups Specs.Geo0702.Holonomy.AmbroseSinger
open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v

/-- A closed graph in the product of the two intrinsic groups gives a
homeomorphism through the open mapping theorem. -/
private theorem component_congr {A B G : Type u} [Group A] [Group B] [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G]
    [IsTopologicalGroup A] [IsTopologicalGroup B] [T2Space A] [T2Space B] [T2Space G]
    [LocallyCompactSpace A] [LocallyCompactSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    (f : A →* G) (g : B →* G) (hf : Function.Injective f) (hg : Function.Injective g)
    (hcf : Continuous f) (hcg : Continuous g) (h : range f = range g)
    (s : Set G) (hs : ∀ a : A, a ∈ connectedComponent 1 ↔ f a ∈ s) :
    ∀ b : B, b ∈ connectedComponent 1 ↔ g b ∈ s := by
  let graph : Subgroup (A × B) := {
    carrier := {z | f z.1 = g z.2}
    one_mem' := by change f 1 = g 1; simp
    mul_mem' := by
      intro a b ha hb
      change f a.1 = g a.2 at ha
      change f b.1 = g b.2 at hb
      change f (a.1 * b.1) = g (a.2 * b.2)
      rw [map_mul, map_mul, ha, hb]
    inv_mem' := by
      intro a ha
      change f a.1 = g a.2 at ha
      change f a.1⁻¹ = g a.2⁻¹
      rw [map_inv, map_inv, ha] }
  have hclosed : IsClosed (graph : Set (A × B)) :=
    isClosed_eq (hcf.comp continuous_fst) (hcg.comp continuous_snd)
  letI : LocallyCompactSpace graph := hclosed.locallyCompactSpace
  letI : SecondCountableTopology graph :=
    (Topology.IsInducing.subtypeVal : IsInducing (Subtype.val : graph → A × B)).secondCountableTopology
  letI : SigmaCompactSpace graph := sigmaCompactSpace_of_locallyCompact_secondCountable
  let l : graph →* A := (MonoidHom.fst A B).comp graph.subtype
  let r : graph →* B := (MonoidHom.snd A B).comp graph.subtype
  have hl : Function.Bijective l := by
    constructor
    · intro x y hxy
      exact Subtype.ext (Prod.ext hxy
        (hg (x.property.symm.trans ((congrArg f hxy).trans y.property))))
    · intro a
      have hx : f a ∈ range g := h ▸ mem_range_self a
      obtain ⟨b, hb⟩ := hx
      exact ⟨⟨(a, b), hb.symm⟩, rfl⟩
  have hr : Function.Bijective r := by
    constructor
    · intro x y hxy
      exact Subtype.ext (Prod.ext
        (hf (x.property.trans ((congrArg g hxy).trans y.property.symm))) hxy)
    · intro b
      have hx : g b ∈ range f := h.symm ▸ mem_range_self b
      obtain ⟨a, ha⟩ := hx
      exact ⟨⟨(a, b), ha⟩, rfl⟩
  have hcl : Continuous l := continuous_fst.comp continuous_subtype_val
  have hcr : Continuous r := continuous_snd.comp continuous_subtype_val
  let el := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective l hl) hcl
    (l.isOpenMap_of_sigmaCompact hl.surjective hcl)
  let er := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective r hr) hcr
    (r.isOpenMap_of_sigmaCompact hr.surjective hcr)
  let e := er.symm.trans el
  have he (b : B) : f (e b) = g b :=
    (er.symm b).property.trans (congrArg g (er.apply_symm_apply b))
  have he₁ : e 1 = 1 := hf (by rw [he, map_one, map_one])
  have hs₁ : e.symm 1 = 1 := e.injective (by simp [he₁])
  intro b
  rw [← he b, ← hs]
  constructor
  · intro hb
    exact he₁ ▸ e.continuous.mapsTo_connectedComponent 1 hb
  · intro hb
    have hb' := e.symm.continuous.mapsTo_connectedComponent 1 hb
    simpa only [hs₁, e.symm_apply_apply] using hb'

section Rank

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
  {X : CoordinateLiftFamily F ω} {q₀ : {_p : FrameTotal g // True}}
  {D : @Specs.Geo0702.Holonomy.OrbitAtlas.Atlas _ _ F.topology _ _ X.field q₀}

/-- Apply orbit minimality in any presentation of its intrinsic manifold. -/
private theorem distribution_is_full {m k : ℕ}
    : letI := F.topology
    letI := D.topology
    ∀ (hm : m = orbitDimension X q₀)
    (T : @SmoothManifold m .euclidean (OrbitPoints X q₀) D.topology)
    (_hT : cast (congrArg (fun d => @SmoothManifold d .euclidean (OrbitPoints X q₀) D.topology)
      hm) T = D.manifold),
    ∀ {cot : CotangentBundle T} (dist : SmoothDistribution cot k)
      (hj : IsSmoothMap T F.bundle.totalManifold Subtype.val),
      IsInvolutive dist →
      (∀ q, horizontalSpace F.bundle ω.connection q.val ≤
        (dist.fiber q).map (differential T F.bundle.totalManifold Subtype.val hj q)) →
      ∀ q, dist.fiber q = ⊤ := by
  letI := F.topology
  letI := D.topology
  intro hm T hT
  subst m
  change T = D.manifold at hT
  subst T
  intro cot dist hj hinv hhor
  apply Geo0702.Holonomy.OrbitMinimality.orbit_minimality X.field q₀ D dist hinv
  rintro ⟨i, j⟩ q hq
  let p : (X.field (i, j)).domain := ⟨q.val, hq⟩
  have hp : F.bundle.proj q.val ∈ (X.charts i).source := by
    have h := hq
    change q.val ∈ ((X.field (i, j)).domain : Set _) at h
    rw [X.domain] at h
    exact h
  let e := SmoothManifolds.coordinateDerivationEquiv S (F.bundle.proj q.val)
    (X.charts i) (X.charts_mem i) hp
  have he := SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates S (F.bundle.proj q.val)
    (X.charts i) (X.charts_mem i) hp
  exact hhor q ((X.lifts i j p e he).symm ▸
    (ω.horizontalLift q.val (e.symm (Pi.single j 1))).property)

variable [ConnectedSpace M]
  {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
  {K : FiberGroup hC X q₀ D}

/-- Orbit minimality makes the curvature distribution full rank. Injectivity
of the immersed subgroup differential then identifies its entire matrix range. -/
private theorem curvature_eq_holonomy (Q : LeafPrincipal hC X q₀ D K) (R : Tensor B)
    (hsub : curvatureSpanInFrame C R q₀ ≤ holonomyLieAlgebra K)
    (hDist : HasCurvatureDistribution Q R) :
    curvatureSpanInFrame C R q₀ = holonomyLieAlgebra K := by
  letI := F.topology
  letI := D.topology
  letI := K.topology
  obtain ⟨hj, conn, hhor, cot, dist, hfib, hinv⟩ := hDist
  have hmap (q : OrbitPoints X q₀) : horizontalSpace F.bundle ω.connection q.val ≤
      (dist.fiber q).map
        (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) := by
    have hle : Specs.Geo0702.Core.Principal.horizontalSpace Q.bundle conn q ≤ dist.fiber q :=
      (hfib q).symm ▸ le_sup_left
    exact (hhor q).ge.trans (Submodule.map_mono hle)
  have hfull := distribution_is_full Q.dimension_eq Q.bundle.totalManifold Q.manifold_eq
    dist hj hinv hmap
  let q : OrbitPoints X q₀ := ⟨q₀, ⟨[], trivial, rfl⟩⟩
  have hdim := (SmoothManifolds.DistributionTests.fiber_ranks dist q).2.1
  have ht : Module.finrank ℝ (TangentSpace Q.bundle.totalManifold q) =
      n + (orbitDimension X q₀ - n) :=
    (SmoothManifolds.tangent_dimension Q.bundle.totalManifold q).2
  have htop : Module.finrank ℝ
      (↥(⊤ : Submodule ℝ (TangentSpace Q.bundle.totalManifold q))) =
        n + (orbitDimension X q₀ - n) := (finrank_top ℝ (TangentSpace Q.bundle.totalManifold q)).trans ht
  have hrank : n + (orbitDimension X q₀ - n) =
      n + Module.finrank ℝ ↥(curvatureSpanInFrame C R q₀) :=
    htop.symm.trans ((hfull q) ▸ hdim)
  have hInc : Function.Injective (groupInclusionDifferential K) :=
    (SmoothManifolds.MapClasses.smooth_tangent_invariants K.manifold L Subtype.val
      K.immersion.1 1 _ (differential_spec K.manifold L Subtype.val K.immersion.1 1)).2.1.mp
        (K.immersion.2 1)
  have hMat : Function.Injective
      ((LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
        (ω.lieMatrix.toLinearMap.comp (groupInclusionDifferential K))) :=
    Subtype.val_injective.comp (ω.lieMatrix.injective.comp hInc)
  have hRange : Module.finrank ℝ (holonomyLieAlgebra K) = orbitDimension X q₀ - n :=
    (LinearMap.finrank_range_of_inj hMat).trans (SmoothManifolds.tangent_dimension K.manifold 1).2
  exact Submodule.eq_of_le_of_finrank_le hsub (by omega)

end Rank

private theorem subgroup_topology_data {G : Type u} [Group G] [TopologicalSpace G]
    (J : Subgroup G) (t : TopologicalSpace J) {d k : ℕ}
    (L : SmoothManifold d .euclidean G) (T : @SmoothManifold k .euclidean J t)
    (H : @LieGroupStructure k J t _ T)
    (hi : @IsSmoothMap k d .euclidean .euclidean J G t _ T L Subtype.val) :
    letI := t
    IsTopologicalGroup J ∧ LocallyCompactSpace J ∧ SecondCountableTopology J ∧
      T2Space J ∧ Continuous (Subtype.val : J → G) := by
  letI := t
  exact ⟨Geo0702.lieGroup_isTopologicalGroup H,
    SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold, T.topologicalManifold.secondCountable,
    T.topologicalManifold.hausdorff, continuous_iff_continuousAt.mpr fun x => (hi x).1⟩

private theorem component_of_same_subgroup {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    {J K : Subgroup G} (h : J = K) (tJ : TopologicalSpace J) (tK : TopologicalSpace K)
    (hJ : letI := tJ; IsTopologicalGroup J ∧ LocallyCompactSpace J ∧ SecondCountableTopology J ∧
      T2Space J ∧ Continuous (Subtype.val : J → G))
    (hK : letI := tK; IsTopologicalGroup K ∧ LocallyCompactSpace K ∧ SecondCountableTopology K ∧
      T2Space K ∧ Continuous (Subtype.val : K → G))
    (s : Set G)
    (hs : ∀ x : J, x ∈ @connectedComponent J tJ 1 ↔ x.val ∈ s) :
    ∀ x : K, x ∈ @connectedComponent K tK 1 ↔ x.val ∈ s := by
  have hr : range J.subtype = range K.subtype := by rw [h]
  exact @component_congr J K G _ _ _ tJ tK _ hJ.1 hK.1 hJ.2.2.2.1 hK.2.2.2.1 _
    hJ.2.1 hK.2.1 hJ.2.2.1 hK.2.2.1 J.subtype K.subtype
    Subtype.val_injective Subtype.val_injective hJ.2.2.2.2 hK.2.2.2.2 hr s hs

theorem ambroseSinger_conditional
    (hHol : OrthonormalHolonomyLieGroups.{u,v})
    (hCurv : CurvatureDistributionExists.{u,v}) : AmbroseSingerType.{u,v} := by
  intro n r M _ _ S ι E _ _ _ B g C hC
  obtain ⟨R, hR, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique C
  refine ⟨R, hR, ?_⟩
  obtain ⟨L₁, H₁, F₁, ω₁, X₁, h₁⟩ := hHol g C hC
  obtain ⟨L, H, F, ω, X, h₂⟩ := hCurv g C hC R hR
  intro p
  refine ⟨Geo0702.Holonomy.CurvatureSpan.span_skew_adjoint C R g p hR hC, ?_⟩
  letI := F.topology
  obtain ⟨chart, _, hp⟩ := F.bundle.covers p
  let q := chart.section ⟨p, hp⟩
  have hbase : q.val.1 = p :=
    (F.projection q).symm.trans (Specs.Geo0702.Core.Principal.PrincipalChart.section_proj chart ⟨p, hp⟩)
  let e : MetricFrame (r := r) (g.form p) := hbase ▸ q.val.2
  let q₀ : {_p : FrameTotal g // True} := ⟨⟨p, e⟩, trivial⟩
  obtain ⟨D₁, _, _, _, _, K₁, _, hcomp⟩ := h₁ q₀
  obtain ⟨D, K, Q, _, hsub, _, hDist⟩ := h₂ q₀
  refine ⟨e, L, H, F, ω, X, D, K, ⟨Q⟩, ?_⟩
  letI := K.topology
  have hsame : K₁.subgroup = K.subgroup :=
    SetLike.coe_injective (K₁.carrier_eq.trans K.carrier_eq.symm)
  refine ⟨component_of_same_subgroup hsame K₁.topology K.topology
    (subgroup_topology_data _ _ L₁ K₁.manifold K₁.lieGroup K₁.immersion.1)
    (subgroup_topology_data _ _ L K.manifold K.lieGroup K.immersion.1)
    _ hcomp, ?_⟩
  let U : TopologicalSpace.Opens K.subgroup :=
    ⟨connectedComponent 1,
      SmoothManifolds.TopologicalManifold.isOpen_connectedComponent
        K.manifold.topologicalManifold 1⟩
  let unit : U := ⟨1, mem_connectedComponent⟩
  let T := Specs.Geo0702.Holonomy.OrbitData.openManifold K.manifold U
  have hj := Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion K.manifold U
  have hi : IsSmoothMap T L (fun k : U => k.val.val) :=
    manifoldContDiff_comp _ _ _ _ K.manifold.smoothStructure.property.1.1
      _ _ hj K.immersion.1
  refine ⟨U.isOpen, hi, ?_⟩
  let J := differential T K.manifold Subtype.val hj unit
  obtain ⟨dJ, hdJ⟩ := SmoothManifolds.NoncompactTopDegreeResults.open_subset_differential
    K.manifold U T (Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas K.manifold U) hj unit
  have hJ : Function.Surjective J := by
    have hEq : J = dJ.toLinearMap := (differential_exists T K.manifold Subtype.val hj unit).unique
      (differential_spec T K.manifold Subtype.val hj unit) hdJ
    rw [hEq]
    exact dJ.surjective
  have chain : differential T L (fun k : U => k.val.val) hi unit =
      (groupInclusionDifferential K).comp J :=
    (differential_exists T L _ hi unit).unique
      (differential_spec T L _ hi unit)
      (differential_comp T K.manifold L Subtype.val Subtype.val hj K.immersion.1 unit _ _
        (differential_spec T K.manifold Subtype.val hj unit)
        (differential_spec K.manifold L Subtype.val K.immersion.1 1))
  change LinearMap.range ((matrixToFiber e.val).toLinearMap.comp
    ((LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
      (ω.lieMatrix.toLinearMap.comp
        (differential T L (fun k : U => k.val.val) hi unit)))) = _
  rw [chain, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hJ)]
  simp only [LinearMap.comp_assoc]
  rw [LinearMap.range_comp]
  change Submodule.map (matrixToFiber e.val).toLinearMap (holonomyLieAlgebra K) = _
  rw [← curvature_eq_holonomy Q R hsub hDist]
  let basis := Pi.basisFun ℝ (Fin r)
  let span := Specs.Geo0702.Holonomy.CurvatureSpan.spanValue C R p
  change ((span.map (e.val.symm.arrowCongr e.val.symm).toLinearMap).map
    (LinearMap.toMatrix basis basis).toLinearMap).map (matrixToFiber e.val).toLinearMap = span
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  have hCancel : (matrixToFiber e.val).toLinearMap.comp
      ((LinearMap.toMatrix basis basis).toLinearMap.comp
        (e.val.symm.arrowCongr e.val.symm).toLinearMap) = LinearMap.id := by
    ext A
    simp [matrixToFiber, basis]
  simp only [LinearMap.comp_assoc, hCancel, Submodule.map_id]

end Geo0702.Holonomy.AmbroseSinger

universe v8_closure_8469b93287e9a2d5_u0 v8_closure_8469b93287e9a2d5_u1
theorem _root_.«Geo0702».«Holonomy».«AmbroseSinger».«ambroseSinger» : _root_.«Specs».«Geo0702».«Holonomy».«AmbroseSinger».«AmbroseSingerType».{v8_closure_8469b93287e9a2d5_u0, v8_closure_8469b93287e9a2d5_u1} :=
  @_root_.«Geo0702».«Holonomy».«AmbroseSinger».«ambroseSinger_conditional».{v8_closure_8469b93287e9a2d5_u0, v8_closure_8469b93287e9a2d5_u1} (@_root_.«Geo0702».«Holonomy».«HolonomyLieGroups».«orthonormalHolonomyLieGroups».{v8_closure_8469b93287e9a2d5_u0, v8_closure_8469b93287e9a2d5_u1}) (@_root_.«Geo0702».«Holonomy».«CurvatureDistribution».«curvatureDistributionExists».{v8_closure_8469b93287e9a2d5_u0, v8_closure_8469b93287e9a2d5_u1})
