import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal
namespace A056.OTTransportData.Spec

def dual_inverse : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)} {u : E n → ℝ} {T : E n → E n},
    Input μ ν f g Λ → ConvexOn ℝ Set.univ u → (∃ K, LipschitzWith K u) →
    OT.IsTransportMap μ ν T →
    (∀ᵐ x ∂(μ : Measure (E n)), HasGradientAt u (T x) x) →
    let ψ := OTPotential.conjugate (fun x => (u x : EReal))
    Λ ⊆ OTPotential.finiteDomain ψ ∧
    LocallyLipschitzOn Λ (OTPotential.realPart ψ) ∧
    ∃ S : E n → E n, Measurable S ∧
      (∀ᵐ y ∂(euclideanVolume n).restrict Λ, OTPotential.HasGradientAt ψ (S y) y) ∧
      ∀ᵐ x ∂(μ : Measure (E n)), S (T x) = x

end A056.OTTransportData.Spec
