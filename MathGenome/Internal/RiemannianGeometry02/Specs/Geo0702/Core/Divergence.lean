import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Core.Divergence

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.BoundaryData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open MeasureTheory

universe u

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- A smooth section of the complexified real tangent bundle in real and imaginary
components. -/
abbrev ComplexFieldValue (S : SmoothManifold n a M) := Field S × Field S

abbrev ComplexFieldType := type_of% @ComplexFieldValue

/-- Closed support of the complex section, the union of its component supports. -/
def complexSupportValue (X : ComplexFieldValue S) : Set M :=
  sectionSupport X.1.val ∪ sectionSupport X.2.val

abbrev ComplexSupportType := type_of% @complexSupportValue

/-- Complex-linear extension of real divergence. -/
def complexDivergenceValue (C : Connection (tangentBundle S))
    (X : ComplexFieldValue S) (p : M) : ℂ :=
  ⟨divergence C X.1 p, divergence C X.2 p⟩

abbrev ComplexDivergenceType := type_of% @complexDivergenceValue

/-- The divergence integral of an interior-supported real field vanishes. -/
def IntegralDivergenceZero : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X : Field S), IsCompact (sectionSupport X.val) →
      sectionSupport X.val ⊆ (intrinsicBoundary S)ᶜ →
      letI : MeasurableSpace M := borel M
      Integrable (divergence C X) (Volume.measureValue g) ∧
        (∫ p, divergence C X p ∂Volume.measureValue g) = 0

/-- The divergence integral of an interior-supported complex field vanishes. -/
def IntegralComplexDivergenceZero : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X : ComplexFieldValue S), IsCompact (complexSupportValue X) →
      complexSupportValue X ⊆ (intrinsicBoundary S)ᶜ →
      letI : MeasurableSpace M := borel M
      Integrable (complexDivergenceValue C X) (Volume.measureValue g) ∧
        (∫ p, complexDivergenceValue C X p ∂Volume.measureValue g) = 0

end Specs.Geo0702.Core.Divergence
