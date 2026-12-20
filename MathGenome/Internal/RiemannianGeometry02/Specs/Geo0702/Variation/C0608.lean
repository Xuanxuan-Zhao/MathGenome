import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.MinimalSecondVariation
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume

set_option autoImplicit false

namespace Specs.Geo0702.Variation.C0608

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData
open P202.MetricData P202.VolumeVariationData
open MeasureTheory
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData
open Specs.Geo0702.Variation.MinimalSecondVariation
open Specs.Geo0702.Core.Volume (measureValue)

universe u

/-- The second derivative for a compactly supported variation with initial speed (fν). -/
def SecondVariation : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}, IsMinimal G →
    ∀ (ν : UnitNormal G) (V : SupportedVariation S T F) (f : NormalTest S),
      HasNormalVelocity V ν f →
      letI : MeasurableSpace M := borel M
      HasDerivAt (deriv (affectedArea V h)) (∫ p, indexIntegrand ν f p ∂measureValue g) 0

/-- Normal stability is nonnegativity for every supported normal initial variation. -/
def StabilityCriterion : Prop := NormalStabilityIffSecondVariation.{u}

/-- On a closed nonempty source with positive normal Ricci curvature the
constant unit test is admissible and its index is strictly negative. -/
def ConstantTestNegative : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (ν : UnitNormal G),
    _root_.Geo0702.IsClosedManifold S → Nonempty M → (∀ p, 0 < normalRicci ν p) →
      letI : MeasurableSpace M := borel M
      ∃ f : NormalTest S, (∀ p, f.val.val p = 1) ∧
        indexForm ν f = -(∫ p, (shapeNormSq ν p + normalRicci ν p) ∂measureValue g) ∧
        indexForm ν f < 0

/-- The constant unit speed gives a genuine variation of strictly negative second variation. -/
def StrictlyNegativeVariation : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) .euclidean N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}, IsMinimal G → ∀ ν : UnitNormal G,
      _root_.Geo0702.IsClosedManifold S → Nonempty M → (∀ p, 0 < normalRicci ν p) →
        ∃ (V : SupportedVariation S T F) (f : NormalTest S),
          (∀ p, f.val.val p = 1) ∧ HasNormalVelocity V ν f ∧
          deriv (deriv (affectedArea V h)) 0 < 0

/-- An empty source has identically zero affected area for every supported variation. -/
def EmptyArea : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [IsEmpty M]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
      affectedArea V h = 0

/-- All normal tests on an empty source have index zero and the source is stable. -/
def EmptyStability : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [IsEmpty M]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (ν : UnitNormal G),
      (∀ f : NormalTest S, indexForm ν f = 0) ∧ IsNormallyStable ν

/-- Strict normal instability, with the empty case included. -/
def InstabilityIffNonempty : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}, IsMinimal G → ∀ ν : UnitNormal G,
      _root_.Geo0702.IsClosedManifold S → (∀ p, 0 < normalRicci ν p) →
        (IsNormallyUnstable ν ↔ Nonempty M)

end Specs.Geo0702.Variation.C0608
