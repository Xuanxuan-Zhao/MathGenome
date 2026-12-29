import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace A056.OTTransportData.Spec

/-- AN20-D01-01, first construction. The least upper bound is taken in ℝ,
so the formula includes the finiteness assertion. -/
def slopeEnvelope : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ D : Set (E n)} {φ : E n → EReal} {T : E n → E n},
    Input μ ν f g Λ →
    (∀ᵐ x ∂(μ : Measure (E n)), x ∈ D) →
    (∀ x ∈ D, T x ∈ OTPotential.subdifferential φ x ∧ T x ∈ Λ) →
    ∃ u : E n → ℝ,
      (∀ z, IsLUB (Set.range fun x : D =>
        OTPotential.realPart φ x + ⟪T x, z - x.val⟫) (u z)) ∧
      ConvexOn ℝ Set.univ u ∧ (∃ K, LipschitzWith K u) ∧
      (∀ x ∈ D, (u x : EReal) = φ x ∧
        T x ∈ OTPotential.subdifferential (fun z => (u z : EReal)) x) ∧
      (∀ᵐ x ∂(μ : Measure (E n)), HasGradientAt u (T x) x) ∧
      ∀ z, OTPotential.subdifferential (fun w => (u w : EReal)) z ⊆ closure Λ

end A056.OTTransportData.Spec
