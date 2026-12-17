import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealUnitInvariance
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitValuations

open MeasureTheory Set

namespace ArithmeticShiftLaws.DilationErgodicSpec

open PartialDilationsSpec

/-- Ergodicity on every finite open position interval, for bounded real observables. -/
def scalarErgodicityStatement : Prop :=
  ∀ (C : ℝ), 0 < C → ∀ (f : Space → ℝ), Measurable f →
    (∃ M : ℝ, ∀ x : Space, x.2 ∈ Ioo (0 : ℝ) C → ‖f x‖ ≤ M) →
    (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d C)] f ∘ dilation c d) →
    ∃ y : ℝ, f =ᵐ[ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) C)] fun _ => y

/-- The same ergodicity for maps into a standard Borel space. -/
def standardBorelErgodicityStatement : Prop :=
  ∀ {S : Type} [MeasurableSpace S] [StandardBorelSpace S],
    ∀ (C : ℝ), 0 < C → ∀ (f : Space → S), Measurable f →
    (∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
      f =ᵐ[ambientMeasure.restrict (domain c d C)] f ∘ dilation c d) →
    ∃ y : S, f =ᵐ[ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) C)] fun _ => y

end ArithmeticShiftLaws.DilationErgodicSpec
