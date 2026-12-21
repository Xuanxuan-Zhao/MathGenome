import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HadamardDistanceHessian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory
open scoped ContDiff Manifold
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.LengthDistance Specs.GeoEleven.LeviCivitaBasic
open Specs.GeoEleven.RiemannianDefs
open Specs.AN06.Groups.Haar (compactHaar_expected)

namespace Specs.GeoEleven.CompactFixedPoint

local instance {Q : Type*} [TopologicalSpace Q] : MeasurableSpace Q := borel Q
local instance {Q : Type*} [TopologicalSpace Q] : BorelSpace Q := ⟨rfl⟩

/-- The Haar average of half the squared distance to a compact orbit on a
Hadamard manifold has a unique global minimizer, fixed by the action. -/
def compactFixedPointType : Prop :=
  ∀ {E M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    [ConnectedSpace M] [SimplyConnectedSpace M]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [CompactSpace Q]
    [MulAction Q M] [ContinuousSMul Q M]
    (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
    ∀ (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)), RepresentsAffineCurvatureValue C R →
    (∀ (p : M) (v w : TangentSpace 𝓘(ℝ, E) p) (h : LinearIndependent ℝ ![v, w]),
      sectionalCurvatureValue g R p v w h ≤ 0) →
    completeDef g →
    (∀ q : Q, ∃ f : RiemannianIsometryValue g g, ∀ x : M, f.val x = q • x) →
    ∀ o : M,
    let F : M → ℝ := fun x => ∫ q : Q, (distanceDef g x (q • o)) ^ 2 / 2 ∂compactHaar_expected Q
    Continuous F ∧ (∀ c : ℝ, IsCompact {x | F x ≤ c}) ∧
    (∀ (q : Q) (x : M), F (q • x) = F x) ∧
    ∃ p : M, (∀ x : M, F p ≤ F x) ∧
      (∀ x : M, (∀ y : M, F x ≤ F y) → x = p) ∧ (∀ q : Q, q • p = p)

end Specs.GeoEleven.CompactFixedPoint
