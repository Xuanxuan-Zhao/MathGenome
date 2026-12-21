import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.FieldBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.SmoothFlows
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped ContDiff Manifold
open SmoothManifolds.MaximalFlowData

namespace Specs.GeoEleven.FlowBracket

/-- The derivative of the inverse-time pullback at zero, measured in the
fixed tangent fiber by the differential of an extended chart at the base point.
The maximal flow is defined on a neighborhood of zero at each base point. -/
def derivative_zeroType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ (X Y : (p : M) → TangentSpace 𝓘(ℝ, E) p),
    Fields.SmoothFieldValue 𝓘(ℝ, E) X → Fields.SmoothFieldValue 𝓘(ℝ, E) Y →
    ∀ (F : CurveFamily M), SmoothFlows.MaximalFamily X F → ∀ p : M,
      let c := extChartAt 𝓘(ℝ, E) p
      HasDerivAt
        (fun t : ℝ =>
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun q => F.curve q (-t)) (F.curve p t)
              (Y (F.curve p t))))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p (Fields.fieldBracketValue 𝓘(ℝ, E) X Y p)) 0

end Specs.GeoEleven.FlowBracket
