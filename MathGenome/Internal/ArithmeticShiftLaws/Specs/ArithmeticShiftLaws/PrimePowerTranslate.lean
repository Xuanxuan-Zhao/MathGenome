import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CocycleTail
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEnergy
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CompensatedSeries

open MeasureTheory Set Filter
open scoped ENNReal

namespace ArithmeticShiftLaws.PrimePowerTranslateSpec

open ResidueSpecs PartialDilationsSpec OrbitCoordinatesSpec UnitCocycleSpec PrimeIncrementsSpec

/-- Solvability on the residue-position probability space is equivalent to finite
energy after the real and finite-conductor unit homomorphisms have been removed. -/
def criterionStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D),
  (∃ f : Space → GStar a b, Measurable f ∧ SatisfiesAdditiveRescaling e A f) ↔
  ∃ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
    Continuous γ ∧ FactorsThroughResidue ψ ∧ energy e A γ ψ < ⊤

/-- The compensated sums have a measurable Haar-probability limit. The formula,
with an arbitrary additive constant, characterizes all measurable solutions. -/
def formulaStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D),
  ∀ (γ : ℝ →+ GStar a b) (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
    Continuous γ → FactorsThroughResidue ψ → energy e A γ ψ < ⊤ →
    ∃ B : profiniteIntValue → GStar a b, Measurable B ∧
      TendstoInMeasure haarValue (compensatedSum e A γ ψ) atTop B ∧
      ∀ f : Space → GStar a b, Measurable f →
        (SatisfiesAdditiveRescaling e A f ↔
          ∃ k : GStar a b,
            ∀ᵐ x ∂(ambientMeasure.restrict (univ ×ˢ Ioo (0 : ℝ) 1)),
              f x = CompensatedSeriesSpec.translate γ ψ B x + k)

/-- The energy criterion determines the two homomorphisms uniquely. -/
def charactersUniqueStatement : Prop :=
  ∀ {D : Type*} [CommRing D] [TopologicalSpace D] {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D),
  ∀ (γ₁ γ₂ : ℝ →+ GStar a b)
    (ψ₁ ψ₂ : profiniteIntValueˣ →* Multiplicative (GStar a b)),
    Continuous γ₁ → FactorsThroughResidue ψ₁ → energy e A γ₁ ψ₁ < ⊤ →
    Continuous γ₂ → FactorsThroughResidue ψ₂ → energy e A γ₂ ψ₂ < ⊤ →
    γ₁ = γ₂ ∧ ψ₁ = ψ₂

/-- Translating the representative law by a lift of the constant absorbs the constant
in quotient coordinates. The resulting law belongs to the same probability orbit. -/
def absorbConstantStatement : Prop :=
  ∀ {D E : Type*} [CommRing D] [Algebra ℂ D] [TopologicalSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module D E] [IsScalarTower ℂ D E] [MeasurableSpace E] [BorelSpace E]
    {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b))
    (ν : Measure E) [IsProbabilityMeasure ν],
    (∀ g ∈ K, pushLaw ν g = ν) →
    ∀ k : GStar a b, ∃ g : Dˣ, unitClass e g = k ∧
      IsProbabilityMeasure (pushLaw ν g) ∧
      ∀ (h h' : Dˣ), unitClass e h' = unitClass e h + k →
        pushLaw ν h' = pushLaw (pushLaw ν g) h

end ArithmeticShiftLaws.PrimePowerTranslateSpec
