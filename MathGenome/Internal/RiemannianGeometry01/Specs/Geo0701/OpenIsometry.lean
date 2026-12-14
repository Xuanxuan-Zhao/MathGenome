import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeIntegration

set_option autoImplicit false

namespace Geo0701.Specs.OpenIsometry

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.ExponentialData P202.PolarIntegrationData
open P202.Geometry.KillingHopf.Transport

universe u v

-- The sort of each signature is the maximum of the two ambient universes.
set_option linter.checkUnivs false in
def OpenIsometryType :=
  ∀ {n : ℕ} {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X},
    RiemannianMetric S → RiemannianMetric T →
      Set M → Set X → (M → X) → (X → M) → Prop

/-- The inverse laws, smoothness and metric preservation apply on the two open subsets. -/
def OpenIsometryValue : OpenIsometryType.{u, v} := fun
    {_} {_} {_} [_] [_] {S} {T} g h U V f j =>
  IsOpen U ∧ IsOpen V ∧ Set.MapsTo f U V ∧ Set.MapsTo j V U ∧
    Set.LeftInvOn j f U ∧ Set.LeftInvOn f j V ∧
    (∀ p ∈ U, ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p ∧
      ∃ L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p),
        CrossDifferential S T f p L ∧
          ∀ a b, pairing h (f p) (L a) (L b) = pairing g p a b) ∧
    (∀ q ∈ V, ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val j q ∧
      ∃ L : TangentSpace T q →ₗ[ℝ] TangentSpace S (j q),
        CrossDifferential T S j q L ∧
          ∀ a b, pairing g (j q) (L a) (L b) = pairing h q a b)

set_option linter.checkUnivs false in
def CenteredPolarIsometryType :=
  ∀ {n : ℕ} {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    [ConnectedSpace M] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X},
    RiemannianMetric S → RiemannianMetric T → CurveFamily (Phase S) → CurveFamily (Phase T) →
      M → X → ℝ → (M → X) → (X → M) → Prop

/-- The chosen families give the Levi-Civita exponentials. The polar identity
uses a single linear equivalence preserving the pairings at the centers. -/
def CenteredPolarIsometryValue : CenteredPolarIsometryType.{u, v} := fun
    {_} {_} {_} [_] [_] [_] [_] {S} {T} g h F G p o R f j =>
  OpenIsometryValue g h (metricBall g p R) (metricBall h o R) f j ∧
    f p = o ∧
    (∃ C : Connection (tangentBundle S), IsLeviCivita g C ∧ IsMaximalFamily S C F) ∧
    (∃ D : Connection (tangentBundle T), IsLeviCivita h D ∧ IsMaximalFamily T D G) ∧
    ∃ A : TangentSpace S p ≃ₗ[ℝ] TangentSpace T o,
      (∀ a b, pairing h o (A a) (A b) = pairing g p a b) ∧
      ∀ w : TangentSpace S p, tangentNorm g p w < R →
        (⟨p, w⟩ : Phase S) ∈ exponentialDomain F ∧
        (⟨o, A w⟩ : Phase T) ∈ exponentialDomain G ∧
        f (fiberExponential F p w) = fiberExponential G o (A w)

end Geo0701.Specs.OpenIsometry
