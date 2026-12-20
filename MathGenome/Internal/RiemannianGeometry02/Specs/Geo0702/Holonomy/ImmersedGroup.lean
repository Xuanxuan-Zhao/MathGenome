import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Accessible
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.MapClasses

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.ImmersedGroup

open Set Bundle _root_.Geo0702
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
  _root_.SmoothManifolds.MapClassData
open P202.ConnectionData
open _root_.Geo0702.FrameData Specs.Geo0702.Core.Frames
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.OrbitData
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open scoped Matrix

universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}

local notation "P" => {p : FrameTotal g // True}

variable [ConnectedSpace M]

/-- Full loop holonomy in the initial orthonormal frame. The group variable
is expressed in matrix coordinates, with a universe lift for the frame action. -/
def matrixHolonomy (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (u₀ : P) : Set (ULift.{u} (O r)) :=
  {k | ∃ T : fiberOrthogonalGroupValue (g.form u₀.val.1),
    T ∈ fullHolonomyValue C g hC u₀.val.1 ∧
    ∀ z : Euclidean r, (T : E u₀.val.1 ≃ₗ[ℝ] E u₀.val.1) (u₀.val.2.val z) =
      u₀.val.2.val ((k.down : Mat r) *ᵥ z)}

variable [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}

/-- The actual orbit point set, separately from its intrinsic topology. -/
abbrev OrbitPoints (X : CoordinateLiftFamily F ω) (u₀ : P) :=
  @orbit _ P F.topology _ _ X.field u₀

/-- The fibre as a subset of the actual accessible orbit. -/
abbrev VerticalFiber (X : CoordinateLiftFamily F ω) (u₀ : P) : Set (OrbitPoints X u₀) :=
  letI := F.topology
  {q | F.bundle.proj q.val = u₀.val.1}

abbrev orbitDimension (X : CoordinateLiftFamily F ω) (u₀ : P) : ℕ :=
  Module.finrank ℝ (@distribution _ P F.topology _ _ X.field u₀)

/-- The Lie group on the loop-transport subgroup, with its smooth structure
specified by the fibre of the actual accessible orbit. -/
structure FiberGroup (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (X : CoordinateLiftFamily F ω) (u₀ : P) (D : @OrbitAtlas.Atlas _ P F.topology _ _ X.field u₀) where
  subgroup : Subgroup (ULift.{u} (O r))
  carrier_eq : (subgroup : Set _) = matrixHolonomy hC u₀
  topology : TopologicalSpace subgroup
  manifold : @SmoothManifold (orbitDimension X u₀ - n)
    .euclidean subgroup topology
  lieGroup : @LieGroupStructure _ subgroup topology _ manifold
  immersion : letI := topology
    IsSmoothMap manifold L Subtype.val ∧ IsImmersion manifold L Subtype.val
  fiberEquiv : @Equiv subgroup
    (VerticalFiber X u₀)
  frame_eq : letI := F.topology
    ∀ a, (fiberEquiv a).val.val = F.bundle.action.act u₀ a.val
  fiberManifold : letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    SmoothManifold (orbitDimension X u₀ - n) .euclidean
      (VerticalFiber X u₀)
  fiber_embedding : letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    IsSmoothEmbedding fiberManifold D.manifold Subtype.val
  fiber_diffeomorphism : letI := F.topology
    letI : TopologicalSpace (OrbitPoints X u₀) := D.topology
    letI := topology
    IsSmoothMap manifold fiberManifold fiberEquiv ∧
      IsSmoothMap fiberManifold manifold fiberEquiv.symm

/-- The full loop holonomy is an immersed Lie subgroup, simultaneously for
all initial frames in the accessible-leaf construction. -/
def ImmersedGroupExists : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form),
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      ∀ u₀ : {p : FrameTotal g // True},
        ∃ D : OrbitAtlas.Atlas X.field u₀,
          LiftsHorizontalPaths X u₀ D ∧ HorizontalEndpoints X u₀ ∧
            Projection X u₀ D ∧ HolonomyFiber X u₀ hC ∧
            Nonempty (FiberGroup hC X u₀ D)

end Specs.Geo0702.Holonomy.ImmersedGroup
