import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PartialDilations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Probability.Kernel.Defs

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.UnitCocycleSpec

noncomputable section

/-- Prime-power unit labels, with the value at exponent zero shared by all primes. -/
abbrev PrimePowerLabels (B : Type*) [CommRing B] :=
  {A : Nat.Primes → ℕ → Bˣ // ∀ p, A p 0 = 1}

/-- The multiplier for the residue dilation `z ↦ cz/d`.
The shared finite valuation has value zero at a zero local coordinate. -/
def rescalingMultiplier {B : Type*} [CommRing B] (A : PrimePowerLabels B)
    (c d : ℕ) [NeZero d] (z : ResidueSpecs.profiniteIntValue) : Bˣ :=
  let z' := (PartialDilationsSpec.dilation c d (z, 0)).1
  ∏ p ∈ ((c * d).primeFactors.subtype Nat.Prime),
    A.val p (ResidueSpecs.valuationValue p z') * (A.val p (ResidueSpecs.valuationValue p z))⁻¹

/-- For a commutative algebra the right action `ξ ↦ ξ a` is written as scalar multiplication. -/
def pushLaw {B E : Type*} [CommRing B] [AddCommMonoid E] [Module B E]
    [MeasurableSpace E] (ρ : Measure E) (a : Bˣ) : Measure E :=
  Measure.map (fun ξ : E => (a : B) • ξ) ρ

/-- The equation on the probability space of residues and positions in `(0, 1)`. -/
def SatisfiesRescaling {B E : Type*} [CommRing B] [Algebra ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (A : PrimePowerLabels B) (ρ : Kernel PartialDilationsSpec.Space E) [IsMarkovKernel ρ] : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d], c.Coprime d →
    ∀ᵐ x ∂(PartialDilationsSpec.ambientMeasure.restrict (PartialDilationsSpec.domain c d 1)),
      ρ (PartialDilationsSpec.dilation c d x) = pushLaw (ρ x) (rescalingMultiplier A c d x.1)

abbrev primePowerLabelsType := type_of% PrimePowerLabels
abbrev rescalingMultiplierType := type_of% @rescalingMultiplier
abbrev pushLawType := type_of% @pushLaw
abbrev satisfiesRescalingType := type_of% @SatisfiesRescaling

def measurableActionStatement : Prop :=
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E] (a : Bˣ),
    Measurable (fun ξ : E => (a : B) • ξ)

def pushLawProbabilityStatement : Prop :=
  ∀ {B E : Type*} [CommRing B] [Algebra ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [Module B E] [IsScalarTower ℂ B E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (a : Bˣ),
    IsProbabilityMeasure (pushLaw ρ a)

end

end ArithmeticShiftLaws.UnitCocycleSpec
