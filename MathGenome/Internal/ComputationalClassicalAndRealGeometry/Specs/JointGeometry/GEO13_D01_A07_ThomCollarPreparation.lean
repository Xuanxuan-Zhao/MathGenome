import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PTCollapse_Closed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeTransverse
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.BoundaryRegularLevels

open Set
open scoped unitInterval ContDiff Matrix.Norms.Elementwise
open JointGeometry.PTCollapse.Specs JointGeometry.MO.Specs JointGeometry.Spectra.Specs
open JointGeometry.UniversalBundle JointGeometry.RelativeSmoothing JointGeometry.RelativeTransverse
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MapClassData SmoothManifolds.BoundaryData
open SmoothManifolds.EuclideanTubularData (NormalTotal normalAddition)
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open SmoothManifolds.BoundaryRegularLevelData (IsNaturalBoundaryStructure)

namespace JointGeometry.ThomNullbordism.Specs

/-- The coordinatewise clamp extending the cube chart to all Euclidean coordinates. -/
noncomputable def pointInCube {q : ℕ} (L : ℝ) (y : Euclidean q) : Fin q → I :=
  fun i => Set.projIcc 0 1 zero_le_one ((y i / L + 1) / 2)

/-- The ambient image of the open normal disk used by the endpoint collapse. -/
def openTubeImage {d n : ℕ} {E : Embedded d n} (U : Placement E) : Set (Euclidean (d + n)) :=
  {y | ∃ z : NormalTotal E.manifold Subtype.val,
    squaredLength z.val.2 < U.radius ^ 2 ∧ y = normalAddition E.manifold Subtype.val z}

/-- A compact source and finite-stage map ready for relative transversality.
The boundary embedding identifies the incoming end before perturbation. -/
structure PreparedNullbordism {d n : ℕ} (E : Embedded d n) (N : ℕ) where
  M : Type
  topology : TopologicalSpace M
  compact : @CompactSpace M topology
  S : @SmoothManifold ((d + 1) + n) .halfSpace M topology
  SB : SmoothManifold (((d + 1) + n) - 1) .euclidean (intrinsicBoundary S)
  boundaryAtlas_natural : IsNaturalBoundaryStructure S SB
  B : BundleModels n N
  f : C(M, FiniteThom n (Fin N))
  V : Set M
  F : Set M
  V_open : IsOpen V
  F_closed : IsClosed F
  boundary_fixed : intrinsicBoundary S ⊆ interior F
  zeros_in_V : f ⁻¹' zeroSection n N ⊆ V
  avoids_basepoint : ∀ x ∈ V, f x ≠ basepoint onSphere
  SV : SmoothManifold ((d + 1) + n) .halfSpace V
  SV_atlas : SV.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val V V_open)
  smooth_restriction : IsSmoothMap SV B.total (fun x : V =>
    (⟨f x.val, avoids_basepoint x.val x.property⟩ : OpenDisk n N))
  face_atlas : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val)
  transverse_fixed :
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, avoids_basepoint x.val x.property⟩
    ∀ (x : V) (_hxF : x.val ∈ F) (hx : fV x ∈ openZero n N),
      _root_.Specs.Geo06.TransverseInverseImage.TransverseAt SV.smoothStructure.property.1.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1 fV x hx
  transverse_face_fixed :
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, avoids_basepoint x.val x.property⟩
    ∀ (x : atlasBoundary SV.smoothStructure.val) (_hxF : x.val.val ∈ F)
        (hx : fV x.val ∈ openZero n N),
      _root_.Specs.Geo06.TransverseInverseImage.TransverseAt face_atlas.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun q => fV q.val) x hx
  incoming : E.carrier → intrinsicBoundary S
  incoming_embedding : IsSmoothEmbedding E.manifold SB incoming
  incoming_range : range incoming = {p | f p.val ∈ zeroSection n N}

attribute [instance] PreparedNullbordism.topology PreparedNullbordism.compact

def prepareNullbordismType : Prop :=
  ∀ {d n N : ℕ} (E : Embedded d n) (U : Placement E)
    (g : CubicalLoop (d + n) (finiteThomStage n N))
    (H : C(I × (Fin (d + n) → I), finiteThomStage n N)),
    (∀ (t : I), (t : ℝ) ≤ 1 / 3 → ∀ x, H (t, x) = g x) →
    (∀ (t : I), 2 / 3 ≤ (t : ℝ) → ∀ x, H (t, x) = (finiteThomStage n N).point) →
    (∀ (t : I) (x : Fin (d + n) → I), x ∈ Cube.boundary (Fin (d + n)) →
      H (t, x) = (finiteThomStage n N).point) →
    (∀ x, g x ∈ zeroSection n N ↔ cubePoint U.extent x ∈ E.carrier) →
    ContDiffOn ℝ ∞ (fun y => coordinates (g (pointInCube U.extent y))) (openTubeImage U) →
    (∀ p : E.carrier, n ≤ Module.finrank ℝ ((fderiv ℝ (fun y =>
      (coordinates (g (pointInCube U.extent y))).2.2) p.val).toLinearMap.range)) →
    Nonempty (PreparedNullbordism E N)

end JointGeometry.ThomNullbordism.Specs
