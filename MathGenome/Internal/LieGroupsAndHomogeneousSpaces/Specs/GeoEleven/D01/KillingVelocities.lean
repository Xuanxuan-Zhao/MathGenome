import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.KillingComplete
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.FrameCharts
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

open scoped Manifold ContDiff
open SmoothManifolds.MaximalFlowData
open Specs.GeoEleven.FrameCharts

noncomputable section

namespace Specs.GeoEleven.KillingVelocities

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "I" => 𝓘(ℝ, E)
local notation "B" => frameModel E
local notation "L" => E →L[ℝ] E
local notation "C" => 𝓘(ℝ, E × L)

abbrev SmoothFields (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :=
  Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace (𝓘(ℝ, E)) (M := M)⟯

local notation "Metric" => _root_.GeoEleven.RiemannianMetricData (M := M) I

/-- The subspace has precisely the smooth fields with vanishing metric Lie derivative. -/
abbrev KillingSubmodule (g : Metric) : Type _ :=
  {S : Submodule ℝ (SmoothFields E M) //
    ∀ V : SmoothFields E M, V ∈ S ↔ KillingFlow.isKillingValue g V}

variable [FiniteDimensional ℝ E]
  {h : IsOpen (frameSet E M)} (u : frameOpen h)

/-- The coordinate field in the chart at the base point of the frame. -/
def coordinateField (V : SmoothFields E M) (z : E) : E :=
  let c := extChartAt I u.val.1
  mfderiv I I c (c.symm z) (V (c.symm z))

/-- The frame itself written in the same coordinate chart. -/
def coordinateFrame : L :=
  (mfderiv I I (extChartAt I u.val.1) u.val.1).comp u.val.2

/-- The local components of the infinitesimal frame lift. -/
def velocityCoordinates (V : SmoothFields E M) : E × L :=
  let z := extChartAt I u.val.1 u.val.1
  (coordinateField u V z, (fderiv ℝ (coordinateField u V) z).comp (coordinateFrame u))

/-- Transport the coordinate velocity to the tangent space of the frame bundle. -/
def frameVelocity (V : SmoothFields E M) : TangentSpace B u :=
  let c := extChartAt B u
  mfderiv C B c.symm (c u) (velocityCoordinates u V)

abbrev VelocityLinearMap :=
  {J : SmoothFields E M →ₗ[ℝ] TangentSpace B u //
    ∀ V, J V = frameVelocity u V}

/-- The path of frames obtained by lifting the time maps of an isometric flow. -/
def liftedFlow (g : Metric) (u : frameOpen h) (φ : ℝ → IsometryFrames.isometryGroupValue g) (t : ℝ) : frameOpen h :=
  let v := IsometryFrames.isometryFrameLiftValue (φ t) ⟨u.val.1, (show u.val.2.IsInvertible from u.property).choose⟩
  ⟨⟨v.1, v.2.toContinuousLinearMap⟩, ⟨v.2, rfl⟩⟩

/-- The flow, represented both by its integral curves and by its isometric time maps. -/
def IsGlobalIsometricFlow (g : Metric) (V : SmoothFields E M) (F : CurveFamily M)
    (φ : ℝ → IsometryFrames.isometryGroupValue g) : Prop :=
  SmoothFlows.MaximalFamily (⇑V) F ∧
  (∀ p, (F.interval p).carrier = Set.univ) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (flow F) ∧
  (∀ t p, (φ t).val p = F.curve p t)

abbrev LiftedFlowHasVelocity (g : Metric) : Prop :=
  ∀ (V : SmoothFields E M) (F : CurveFamily M)
    (φ : ℝ → IsometryFrames.isometryGroupValue g),
    IsGlobalIsometricFlow g V F φ →
    HasMFDerivAt 𝓘(ℝ, ℝ) B (liftedFlow g u φ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (frameVelocity u V))

variable [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]

/-- The range on Killing fields equals the set of tangent velocities of their global
isometric flows. The range is taken in the actual tangent space at the chosen frame. -/
abbrev VelocityRangeEq (g : Metric)
    (S : KillingSubmodule g) (J : VelocityLinearMap u) :=
  LengthDistance.completeDef g →
  ∀ w : TangentSpace B u,
    w ∈ S.val.map J.val ↔
    ∃ (V : SmoothFields E M) (F : CurveFamily M)
      (φ : ℝ → IsometryFrames.isometryGroupValue g),
      KillingFlow.isKillingValue g V ∧ IsGlobalIsometricFlow g V F φ ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) B (liftedFlow g u φ) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w)

/-- The coordinate expression for the intrinsic velocity. -/
abbrev FrameVelocityInChart :=
  ∀ V : SmoothFields E M,
    mfderiv B C (extChartAt B u) u (frameVelocity u V) = velocityCoordinates u V

abbrev killingSubmodule_existsType :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)),
    Nonempty (KillingSubmodule g)

abbrev velocityLinearMap_existsType :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {h : IsOpen (frameSet E M)} (u : frameOpen h), Nonempty (VelocityLinearMap u)

abbrev frameVelocity_inChartType :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {h : IsOpen (frameSet E M)} (u : frameOpen h), FrameVelocityInChart u

abbrev liftedFlow_hasVelocityType :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    {h : IsOpen (frameSet E M)} (u : frameOpen h), LiftedFlowHasVelocity u g

abbrev velocityRange_eqType :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    {h : IsOpen (frameSet E M)} (u : frameOpen h)
    (S : KillingSubmodule g) (J : VelocityLinearMap u), VelocityRangeEq u g S J

end Specs.GeoEleven.KillingVelocities
