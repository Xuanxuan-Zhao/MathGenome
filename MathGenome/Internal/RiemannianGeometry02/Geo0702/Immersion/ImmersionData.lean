import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0601

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

noncomputable section

namespace Geo0702.Immersion.ImmersionData

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.ConnectionData
open Specs.Geo0702.Immersion.ImmersionData (ambientBundle InducedMetricExists GeometryExists)

universe u

abbrev NormalFiber := @Specs.Geo0702.Immersion.ImmersionData.NormalFiber
abbrev normalSpace := @Specs.Geo0702.Immersion.ImmersionData.normalSpace
abbrev tangentProjection := @Specs.Geo0702.Immersion.ImmersionData.tangentProjection
abbrev normalProjection := @Specs.Geo0702.Immersion.ImmersionData.normalProjection
abbrev Geometry := @Specs.Geo0702.Immersion.ImmersionData.Geometry
abbrev IsMinimal := @Specs.Geo0702.Immersion.ImmersionData.IsMinimal
abbrev NormalData := @Specs.Geo0702.Immersion.ImmersionData.NormalData
abbrev Realization := @Specs.Geo0702.Immersion.ImmersionData.Realization
abbrev Congruent := @Specs.Geo0702.Immersion.ImmersionData.Congruent

/-- The source tangent metric (g = F^*h). -/
noncomputable abbrev inducedMetric {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {F : M → N} (i : P202.MetricData.SmoothImmersion S T F)
    (h : RiemannianMetric T) : RiemannianMetric S :=
  P202.Geometry.SmoothMetrics.pullbackMetric h F i

theorem inducedMetric_exists : InducedMetricExists.{u} := by
  intro n m a b M N _ _ S T F i h
  exact ⟨inducedMetric i h, fun _ _ _ => rfl⟩

/-- The Gauss–Weingarten data on the canonical pullback, for a given isometric immersion. -/
theorem geometry_exists : GeometryExists.{u} := by
  intro n m a b M N _ _ S T F i g h hi
  obtain ⟨C, hC, _⟩ := leviCivita_exists_unique g
  obtain ⟨K, hK, _⟩ := leviCivita_exists_unique h
  letI := (ambientBundle i).space.topology
  obtain ⟨hP, D, W, hform, hDP, hGW⟩ :=
    Geo0701.C0601.gaussWeingarten g h F i hi C K hC hK
  letI := W.orthogonal.right.topology
  obtain ⟨_, CN, hN, B, A, _, hNform, hNcompat, hB, hCN, hBsmooth,
    hAsmooth, hBsymm, hA, _⟩ := hGW
  refine ⟨{
    isometric := hi
    ambientMetric := hP
    ambientForm := hform
    splitting := W
    ambientLeviCivita := K
    isAmbientLeviCivita := hK
    ambientConnection := D
    isPullback := hDP
    normalMetric := hN
    normalForm := ?_
    normalConnection := CN
    normalMetricCompatible := hNcompat
    secondFundamental := B
    secondFundamental_smooth := hBsmooth
    secondFundamental_symmetric := hBsymm
    secondFundamental_eq_projection := ?_
    normalConnection_eq_projection := ?_
    shape := A
    shape_pairing := ?_
    shape_smooth := hAsmooth
  }⟩
  · intro p v w
    exact (hNform p v w).trans (congrArg (fun L => L v.val w.val) (hform p))
  · intro X Y
    obtain ⟨V, hV, _, hproj, _⟩ := hB X Y
    exact ⟨V, hV, hproj⟩
  · intro X ξ
    obtain ⟨U, hU, hproj, _, _⟩ := hCN X ξ
    exact ⟨U, hU, hproj⟩
  · intro p ξ v w
    exact (hA p ξ v w).trans (hNform p (B p v w) ξ).symm

/-- The construction for every smooth immersion, using its induced source metric. -/
noncomputable def immersionGeometry {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {F : M → N} (i : P202.MetricData.SmoothImmersion S T F)
    (h : RiemannianMetric T) : Geometry i (inducedMetric i h) h :=
  Classical.choice (geometry_exists i (inducedMetric i h) h (fun _ _ _ => rfl))

end Geo0702.Immersion.ImmersionData
