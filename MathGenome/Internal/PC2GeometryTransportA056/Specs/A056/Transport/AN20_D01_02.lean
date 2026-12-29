import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportData

open MeasureTheory
open scoped ENNReal
namespace A056.OTTransportData.Spec

/-- AN20-D01-02. The Alexandrov measure is exhibited as a Borel pushforward.
T and g are total Borel representatives. The exceptional-set assertion also
allows arbitrary full-measure domains of definition for those representatives. -/
def alexandrov : Prop :=
  ∀ {n : ℕ} {μ ν : ProbabilityMeasure (E n)} {f g : E n → ℝ≥0∞}
    {Λ : Set (E n)} {u : E n → ℝ} {T S : E n → E n},
    Input μ ν f g Λ → Solution μ ν Λ u T S →
    let m := euclideanVolume n
    let MA := (m.restrict Λ).map S
    let image := OTPotential.subgradientImage (fun x => (u x : EReal))
    (∀ D F : Set (E n), (∀ᵐ x ∂(μ : Measure (E n)), x ∈ D) →
      (∀ᵐ y ∂m, y ∈ F) →
      ∀ᵐ x ∂m, 0 < f x → x ∈ D ∧ T x ∈ F ∧ HasGradientAt u (T x) x ∧
        T x ∈ Λ ∧ 0 < g (T x) ∧ g (T x) < ∞) ∧
    ∀ A : Set (E n), MeasurableSet A →
      NullMeasurableSet (image A) m ∧ m (image A) = MA A ∧
      (∫⁻ y in image A, g y ∂m) = ∫⁻ x in A, f x ∂m ∧
      MA A = (∫⁻ x in A, if 0 < f x ∧ 0 < g (T x) ∧ g (T x) < ∞
                         then f x / g (T x) else 0 ∂m) ∧
      ∀ a b : ℝ≥0∞, 0 < a → b < ∞ →
        (∀ᵐ y ∂m.restrict Λ, a ≤ g y ∧ g y ≤ b) →
        b⁻¹ * (∫⁻ x in A, f x ∂m) ≤ MA A ∧ MA A ≤ a⁻¹ * (∫⁻ x in A, f x ∂m)

end A056.OTTransportData.Spec
