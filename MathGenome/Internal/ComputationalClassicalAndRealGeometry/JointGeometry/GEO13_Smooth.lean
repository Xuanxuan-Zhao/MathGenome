import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Bundle
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.EmbeddedComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import Mathlib.Topology.LocalAtTarget

namespace JointGeometry.Smooth

open Specs.JointGeometry.GEO13_Smooth
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean ModelChart)
open SmoothManifolds.AtlasData (IsContDiffAtlas maximalExtension)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open Set Topology
open scoped ContDiff

universe u v

abbrev ClosedManifold (n : ℕ) (a : ModelKind) (M : Type u) [TopologicalSpace M] :=
  {S : Manifold n a M // IsClosedManifold S}

theorem boundaryAtlasExists : boundaryAtlasExistsType.{u} :=
  SmoothManifolds.exists_boundary_smoothManifold

theorem boundaryZero : boundaryZeroType.{u} :=
  SmoothManifolds.intrinsicBoundary_zero

theorem inducedBoundaryExists : inducedBoundaryExistsType.{u} := by
  intro n a M _ S
  cases n with
  | zero =>
    have emptyBoundary : IsEmpty (boundary S) :=
      ⟨fun p => Set.notMem_empty p.val (boundaryZero S ▸ p.property)⟩
    let A : Set (ModelChart 0 .euclidean (boundary S)) := ∅
    have hA : IsContDiffAtlas ⊤ A :=
      ⟨fun p => isEmptyElim p, fun _ hc => (Set.notMem_empty _ hc).elim⟩
    let : T2Space M := S.topologicalManifold.hausdorff
    let : SecondCountableTopology M := S.topologicalManifold.secondCountable
    exact ⟨⟨⟨inferInstance, inferInstance, A, hA.1⟩,
      ⟨maximalExtension ⊤ A, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩,
      fun p => isEmptyElim p, trivial⟩
  | succ n => exact boundaryAtlasExists S

theorem boundaryCompact : boundaryCompactType.{u} :=
  fun S => isCompact_iff_compactSpace.mp (SmoothManifolds.isClosed_intrinsicBoundary S).isCompact

theorem closedEuclidean : closedEuclideanType.{u} := by
  intro n a M _ S hS
  obtain ⟨E, hf, hg⟩ :=
    SmoothManifolds.exists_boundaryless_euclidean_smoothManifold S hS.2
  exact ⟨E, ⟨Equiv.refl M, hf, hg⟩, rfl⟩

theorem euclideanAtlasExists : euclideanAtlasExistsType :=
  SmoothManifolds.standardEuclidean_exists

theorem tangentBundleExists : tangentBundleExistsType.{u} :=
  SmoothManifolds.TangentBundle.exists_bundle

theorem ambientTangentEqDifferential : ambientTangentEqDifferentialType := by
  intro n q a M _ S T hT j hj p L F hL hF
  obtain ⟨he, hp⟩ := Classical.choose_spec (S.smoothStructure.property.1.1 p)
  let e : ModelChart n a M := Classical.choose (S.smoothStructure.property.1.1 p)
  obtain ⟨E, hE⟩ := SmoothManifolds.FiniteRegularity.exists_smooth_chart_coordinates S p e he hp
  have hformula (v : Tangent S p) :=
    SmoothManifolds.FiniteRegularity.smooth_jacobian_coordinateDerivative S T j hj p L hL
      e (euclideanChart q) he hT hp (mem_univ _) E F hE hF v
  change LinearMap.range (chartDerivative e (euclideanChart q) j p).toLinearMap = _
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨E.symm v, by simpa using hformula (E.symm v)⟩
  · rintro ⟨v, rfl⟩
    exact ⟨E v, (hformula v).symm⟩

instance (A : FiniteManifold.{u}) : T2Space A.Carrier := by
  let (i : Fin A.count) : T2Space (A.Piece i) := (A.atlas i).topologicalManifold.hausdorff
  infer_instance

instance (A : FiniteManifold.{u}) : SecondCountableTopology A.Carrier := by
  let (i : Fin A.count) : SecondCountableTopology (A.Piece i) :=
    (A.atlas i).topologicalManifold.secondCountable
  infer_instance

theorem finiteManifoldCompact : finiteManifoldCompactType.{u} := by
  intro A
  constructor
  · intro h i
    let := h
    exact (Topology.IsClosedEmbedding.sigmaMk (σ := A.Piece) (i := i)).compactSpace
  · intro h
    let (i : Fin A.count) := h i
    infer_instance

theorem finiteManifoldClosed : finiteManifoldClosedType.{u} := by
  intro A
  constructor
  · intro h i
    refine ⟨(finiteManifoldCompact A).mp h.1 i, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro p hp
    exact Set.notMem_empty (⟨i, p⟩ : A.Carrier)
      (h.2 ▸ (show (⟨i, p⟩ : A.Carrier) ∈ A.boundary from hp))
  · intro h
    refine ⟨(finiteManifoldCompact A).mpr (fun i => (h i).1),
      Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro ⟨i, p⟩ hp
    exact Set.notMem_empty p ((h i).2 ▸ (show p ∈ boundary (A.atlas i) from hp))

theorem finiteBoundaryCompact : finiteBoundaryCompactType.{u} := by
  intro A h
  let := h
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  apply isClosed_sigma_iff.mpr
  intro i
  exact SmoothManifolds.isClosed_intrinsicBoundary (A.atlas i)

theorem finiteSmoothContinuous : finiteSmoothContinuousType.{u,v} := by
  intro A B f hf
  apply continuous_sigma
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨j, g, hg, heq⟩ := hf i x
  exact (continuous_sigmaMk.continuousAt.comp hg.1).congr heq.symm

/-- The intrinsic boundary, with its induced Euclidean atlases on the summands. -/
noncomputable def FiniteManifold.boundaryManifold (A : FiniteManifold.{u}) :
    FiniteManifold.{u} where
  count := A.count
  Piece i := JointGeometry.Smooth.boundary (A.atlas i)
  topology _ := inferInstance
  dim i := A.dim i - 1
  kind _ := .euclidean
  atlas i := Classical.choose (inducedBoundaryExists (A.atlas i))

theorem FiniteManifold.boundaryManifold_induced (A : FiniteManifold.{u}) (i : Fin A.count) :
    HasInducedBoundaryCharts (A.dim i) (A.atlas i) (A.boundaryManifold.atlas i) :=
  (Classical.choose_spec (inducedBoundaryExists (A.atlas i))).2

theorem FiniteManifold.boundaryInclusion_smooth (A : FiniteManifold.{u}) :
    A.boundaryManifold.IsSmoothMap A (fun p => ⟨p.1, p.2.val⟩) := by
  intro i x
  change Fin A.count at i
  exact ⟨i, Subtype.val, (Classical.choose_spec (inducedBoundaryExists (A.atlas i))).1 x,
    Filter.EventuallyEq.rfl⟩

def FiniteManifold.boundaryEquiv (A : FiniteManifold.{u}) :
    A.boundaryManifold.Carrier ≃ A.boundary where
  toFun p := ⟨⟨p.1, p.2.val⟩, p.2.property⟩
  invFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  left_inv := by rintro ⟨i, p⟩; rfl
  right_inv := by rintro ⟨⟨i, p⟩, h⟩; rfl

/-- The disjoint-union topology of the boundary charts is the intrinsic
subspace topology on the boundary. -/
noncomputable def FiniteManifold.boundaryHomeomorph (A : FiniteManifold.{u}) :
    A.boundaryManifold.Carrier ≃ₜ A.boundary :=
  A.boundaryEquiv.toHomeomorphOfContinuousOpen
    (continuous_sigma fun _i => continuous_sigmaMk.restrictPreimage (s := A.boundary))
    (isOpenMap_sigma.mpr fun _i => isOpenMap_sigmaMk.restrictPreimage A.boundary)

def FiniteManifold.Diffeomorph.toHomeomorph {A : FiniteManifold.{u}}
    {B : FiniteManifold.{v}} (e : A.Diffeomorph B) : A.Carrier ≃ₜ B.Carrier where
  toEquiv := e.toEquiv
  continuous_toFun := finiteSmoothContinuous A B _ e.smooth_toFun
  continuous_invFun := finiteSmoothContinuous B A _ e.smooth_invFun

/-- The boundaryless case is definitionally the normal fiber used by the
existing Euclidean tubular-neighborhood theorem. -/
theorem normalFiber_euclidean {n q : ℕ} {M : Type} [TopologicalSpace M]
    (S : Manifold n .euclidean M) (j : M → Euclidean q) (p : M) :
    normalFiber S j p = SmoothManifolds.EuclideanTubularData.normalFiber S j p := rfl

end JointGeometry.Smooth
