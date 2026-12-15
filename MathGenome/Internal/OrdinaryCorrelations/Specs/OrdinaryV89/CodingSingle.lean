import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRiskCopies

open Filter

namespace OrdinaryV89.CodingSingleSpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskCopiesSpec

universe v

/-- Lemma 7.1 in the temporary units of §2.3. The tolerance is uniform in the
multiplier, the marks, the threshold and the test. The seed data and the
constants defining the prime ranges are fixed as the height tends to infinity. -/
def SingleStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {O : Observable P}
    {η : ℝ} (seed : WindowSeed O η),
    seed.M₀ * (seed.K₀ + 1) / (seed.n : ℝ) ≤ η →
    ∀ (C₀ D₀ : ℝ), 1 < D₀ → D₀ + 20 < C₀ →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop,
      ∀ (b d : ℕ+) (w : Marks H C₀) (s : ℝ)
        (q : (pool H C₀ → WithTop ℤ) → Set.Icc (0 : ℝ) 1),
        AdmissibleMultiplier H C₀ b.val → d.val ∈ auxiliaryFactors H →
        |integralRisk seed H C₀ (b * d) w s (residueTest H C₀ q)| ≤
          8 * Real.sqrt η + ε

end OrdinaryV89.CodingSingleSpec
