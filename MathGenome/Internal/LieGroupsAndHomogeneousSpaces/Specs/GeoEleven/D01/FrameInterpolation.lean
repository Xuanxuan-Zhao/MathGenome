import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameCharts

open scoped Manifold ContDiff
open Set Bundle
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open _root_.GeoEleven

namespace Specs.GeoEleven.FrameInterpolation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)

/-- The frame determined by the value and spatial derivative at the base point.
The ambient bundle includes all linear maps, so the expression does not require
a prior invertibility assertion about the derivative. -/
noncomputable def spatialJet (f : M → M) (u : FrameHom E M) : FrameHom E M :=
  ⟨f u.1, (mfderiv I I f u.1).comp u.2⟩

/-- A jointly smooth local interpolant with independent open neighborhoods of
the parameter frame and the spatial point. -/
def IsInterpolation {g : RiemannianMetricData (M := M) I}
    {h : IsOpen (frameSet E M)} (u : frameOpen h)
    (U : Set (frameOpen h)) (V : Set M) (Φ : frameOpen h × M → M) : Prop :=
  ContMDiffOn ((frameModel E).prod I) I ∞ Φ (U ×ˢ V) ∧
  (∀ x ∈ V, Φ (u, x) = x) ∧
  ∀ (f : isometryGroupValue g) (v : frameOpen h),
    v.val = spatialJet f.val u.val → v ∈ U → ∀ x ∈ V, Φ (v, x) = f.val x

/-- Smooth interpolation at the base point with its full first jet, and
smooth interpolation near any point of the connected manifold. -/
def localInterpolationType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (h : IsOpen (frameSet E M))
    (u : frameOpen h) (x₀ : M),
    ∃ (U : Set (frameOpen h)) (V : Set M) (Φ : frameOpen h × M → M),
      IsOpen U ∧ u ∈ U ∧ IsOpen V ∧ x₀ ∈ V ∧ IsInterpolation (g := g) u U V Φ ∧
      (x₀ = u.val.1 → ∀ v ∈ U, spatialJet (fun x => Φ (v, x)) u.val = v.val)

end Specs.GeoEleven.FrameInterpolation
