import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameLimitDirections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryFrameTopology
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.EmbeddedCharts

open scoped ContDiff Manifold Bundle
open Set
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.IsometryFrameTopology Specs.GeoEleven.KillingVelocities

namespace Specs.GeoEleven.IsometryOrbitCharts
noncomputable section

/-- The orbit of a fixed frame carries the embedded structure given by local
ambient slice charts. Its model has the dimension of the actual Killing
velocity subspace at the frame. -/
abbrev embeddedOrbitType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    LengthDistance.completeDef g →
    ∀ {h : IsOpen (frameSet E M)} (u : frameOpen h)
      (S : KillingSubmodule g) (J : VelocityLinearMap u),
    let O := range (frameJet (g := g) u)
    letI : ChartedSpace (E × (E →L[ℝ] E)) (frameOpen h) :=
      inferInstanceAs (ChartedSpace (ModelProd E (E →L[ℝ] E)) (frameOpen h))
    ∃ (A B : Submodule ℝ (E × (E →L[ℝ] E))) (c : ChartedSpace A O),
      Module.finrank ℝ A = Module.finrank ℝ (S.val.map J.val) ∧
      _root_.GeoEleven.IsSliceAtlas (E := E × (E →L[ℝ] E)) B O c ∧
      (letI := c
       IsManifold 𝓘(ℝ, A) ∞ O ∧
         _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) (frameModel E) (Subtype.val : O → frameOpen h))

end

end Specs.GeoEleven.IsometryOrbitCharts
