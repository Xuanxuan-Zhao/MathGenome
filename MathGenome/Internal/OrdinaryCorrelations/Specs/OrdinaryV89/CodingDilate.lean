import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions

open Filter

namespace OrdinaryV89.CodingDilateSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingVersionsSpec

/-- The two dilation comparisons hold on one reference-conull set, simultaneously
in the marks, offset and levels. Every prefix law is absolutely continuous with
respect to this reference law. -/
def DilationComparisons : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ), 0 < H →
    ∀ᵐ y ∂P.toPrefixData.reference,
      ∀ (C₀ : ℝ), PoolReadable H C₀ →
      ∀ (p : pool H C₀) (w : Marks H C₀), (∀ q, w q ∈ Set.Icc 0 1) →
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        let a : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
        (∀ s, risk O H C₀ w (P.D a y) ξ s ≤ risk O H C₀ w y ξ (s - w p)) ∧
        ∀ t, integratedRisk O H C₀ w (P.D a y) ξ t ≤
          integratedRisk O H C₀ w y ξ (t - w p)

end OrdinaryV89.CodingDilateSpec
