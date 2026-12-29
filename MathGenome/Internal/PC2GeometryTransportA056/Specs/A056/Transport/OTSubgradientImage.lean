import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal
namespace A056.OTTransportData.Spec

def subgradientImage : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)} {u : E n → ℝ} {T S : E n → E n},
    Input μ ν f g Λ → Solution μ ν Λ u T S →
    let φ : E n → EReal := fun x => u x
    let m := euclideanVolume n
    ∃ G : Set (E n), MeasurableSet G ∧ G ⊆ Λ ∧ (∀ᵐ y ∂m.restrict Λ, y ∈ G) ∧
      (∀ y ∈ G, OTPotential.HasGradientAt (OTPotential.conjugate φ) (S y) y) ∧
      ∀ A : Set (E n), MeasurableSet A →
        (∀ y ∈ G, y ∈ OTPotential.subgradientImage φ A ↔ S y ∈ A) ∧
        NullMeasurableSet (OTPotential.subgradientImage φ A) m ∧
        m (OTPotential.subgradientImage φ A) = ((m.restrict Λ).map S) A ∧
        (∫⁻ y in OTPotential.subgradientImage φ A, g y ∂m) = (μ : Measure (E n)) A

end A056.OTTransportData.Spec
