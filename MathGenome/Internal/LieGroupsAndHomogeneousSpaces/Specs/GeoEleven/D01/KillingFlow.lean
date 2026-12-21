import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.FlowBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.RiemannianDefs

open Set
open scoped ContDiff Manifold
open SmoothManifolds.MaximalFlowData

namespace Specs.GeoEleven.KillingFlow

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Evaluation of the Lie derivative of the metric on two vector fields. -/
noncomputable def lieMetricValue (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (V X Y : (q : M) → TangentSpace 𝓘(ℝ, E) q) (p : M) : ℝ :=
  (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q => g.inner q (X q) (Y q)) p (V p))
    - g.inner p (Fields.fieldBracketValue 𝓘(ℝ, E) V X p) (Y p)
    - g.inner p (X p) (Fields.fieldBracketValue 𝓘(ℝ, E) V Y p)

/-- A smooth field is Killing when the Lie derivative vanishes on smooth fields. -/
def isKillingValue (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E)) (V : (q : M) → TangentSpace 𝓘(ℝ, E) q) : Prop :=
  Fields.SmoothFieldValue 𝓘(ℝ, E) V ∧
    ∀ (X Y : (q : M) → TangentSpace 𝓘(ℝ, E) q), Fields.SmoothFieldValue 𝓘(ℝ, E) X → Fields.SmoothFieldValue 𝓘(ℝ, E) Y →
      ∀ p : M, lieMetricValue g V X Y p = 0

/-- Preservation on the open domain of each time map of the maximal local flow. -/
def preservesMetricValue (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (F : CurveFamily M) : Prop :=
  ∀ (p : M) (t : ℝ), t ∈ (F.interval p).carrier →
    RiemannianDefs.pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
      (fun q => F.curve q t) g.inner p = g.inner p

end

abbrev lieMetricType := ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M],
  _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ,E) →
  ((p : M) → TangentSpace 𝓘(ℝ,E) p) → ((p : M) → TangentSpace 𝓘(ℝ,E) p) →
  ((p : M) → TangentSpace 𝓘(ℝ,E) p) → M → ℝ
abbrev isKillingType := ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M],
  _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ,E) →
  ((p : M) → TangentSpace 𝓘(ℝ,E) p) → Prop
abbrev preservesMetricType := ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M],
  _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ,E) → CurveFamily M → Prop

/-- The first variation of the metric pullback by the flow, at time zero. -/
def pullback_derivative_zeroType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (V X Y : (p : M) → TangentSpace 𝓘(ℝ, E) p),
    Fields.SmoothFieldValue 𝓘(ℝ, E) V → Fields.SmoothFieldValue 𝓘(ℝ, E) X →
    Fields.SmoothFieldValue 𝓘(ℝ, E) Y →
    ∀ (F : CurveFamily M), SmoothFlows.MaximalFamily V F → ∀ p : M,
      HasDerivAt (fun t : ℝ =>
        RiemannianDefs.pullbackTangentFormValue (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
          (fun q => F.curve q t) g.inner p (X p) (Y p))
        (lieMetricValue g V X Y p) 0

def isKilling_iff_preservesMetricType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (V : (p : M) → TangentSpace 𝓘(ℝ, E) p), Fields.SmoothFieldValue 𝓘(ℝ, E) V →
    ∀ (F : CurveFamily M), SmoothFlows.MaximalFamily V F →
      (isKillingValue g V ↔ preservesMetricValue g F)

/-- The metric speed of an integral curve is constant on its interval of definition. -/
def speed_constantType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M],
  ∀ (g : _root_.GeoEleven.RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (V : (p : M) → TangentSpace 𝓘(ℝ, E) p), isKillingValue g V →
    ∀ (U : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ V U.carrier →
      ∀ s ∈ U.carrier, ∀ t ∈ U.carrier,
        Real.sqrt (g.inner (γ s) (V (γ s)) (V (γ s))) =
          Real.sqrt (g.inner (γ t) (V (γ t)) (V (γ t)))

end Specs.GeoEleven.KillingFlow
