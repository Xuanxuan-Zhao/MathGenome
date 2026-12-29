import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData

open MeasureTheory Topology
open scoped CompactlySupported
namespace A056.LocalSignedRepresentationSpec

def representation : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (L : C_c(X, ℝ) →ₗ[ℝ] ℝ),
    (∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : C_c(X, ℝ)), tsupport f ⊆ K →
        ∀ r : ℝ, 0 ≤ r → (∀ x, |f x| ≤ r) → |L f| ≤ C * r) →
    ∃! μ : LocalVectorMeasure X ℝ,
      IsRadon μ.variation ∧ ∀ (U : RCOpen X) (f : C_c(X, ℝ)), tsupport f ⊆ U.val →
        (∫ᵛ x, f x ∂•(μ.val U)) = L f

end A056.LocalSignedRepresentationSpec
