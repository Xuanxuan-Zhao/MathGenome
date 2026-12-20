import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaData

set_option autoImplicit false

namespace Specs.Geo0702.Variation.MinimalSecondVariation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open P202.MetricData P202.VolumeVariationData
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData

universe u

/-- The second derivative of the affected area for any supported variation
through immersions whose initial velocity is the normal field (f\nu). -/
def MinimalAreaSecondDerivative : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}, IsMinimal G →
    ∀ (ν : UnitNormal G) (V : SupportedVariation S T F) (f : NormalTest S),
      HasNormalVelocity V ν f →
      HasDerivAt (deriv (affectedArea V h)) (indexForm ν f) 0

/-- Normal stability is equivalent to nonnegative second variation for all
supported variations with pointwise normal initial velocity. -/
def NormalStabilityIffSecondVariation : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) .euclidean N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}, IsMinimal G → ∀ ν : UnitNormal G,
      IsNormallyStable ν ↔
        ∀ V : SupportedVariation S T F,
          (∀ p, ∃ r : ℝ,
            cast (congrArg (TangentSpace T) (congrFun V.initial p))
              (variationVelocity V.variation p) = r • ambientNormal ν p) →
          0 ≤ deriv (deriv (affectedArea V h)) 0

end Specs.Geo0702.Variation.MinimalSecondVariation
