import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameCharts

open scoped Manifold ContDiff
open Topology
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open _root_.GeoEleven

namespace Specs.GeoEleven.IsometryFrameTopology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Value and derivative at the base frame, with the topology of the open frame bundle. -/
noncomputable def frameJet {g : RiemannianMetricData (M := M) 𝓘(ℝ, E)}
    {h : IsOpen (frameSet E M)} (u : frameOpen h) (f : isometryGroupValue g) :
    frameOpen h :=
  pushFrame h f.val u (f.val.isInvertible_mfderiv (by simp))

/-- Frames orthonormal for the model inner product obtained by pulling the
metric back along the fixed base frame. -/
def gramFrameSet (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    {h : IsOpen (frameSet E M)} (u : frameOpen h) : Set (frameOpen h) :=
  { v | ∀ a b : E,
    g.inner v.val.1 (v.val.2 a) (v.val.2 b) =
      g.inner u.val.1 (u.val.2 a) (u.val.2 b) }

/-- Evaluation on one base frame embeds the compact-open isometry group into
the frame bundle, and into the bundle of frames with its fixed Gram form. -/
def isometryFrameEmbeddingType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (h : IsOpen (frameSet E M)) (u : frameOpen h),
    letI := isometryCompactOpenTopologyValue g
    IsEmbedding (frameJet (g := g) u) ∧
      ∃ hGram : ∀ f : isometryGroupValue g, frameJet u f ∈ gramFrameSet g u,
        IsEmbedding (fun f : isometryGroupValue g =>
          (⟨frameJet u f, hGram f⟩ : gramFrameSet g u))

end Specs.GeoEleven.IsometryFrameTopology
