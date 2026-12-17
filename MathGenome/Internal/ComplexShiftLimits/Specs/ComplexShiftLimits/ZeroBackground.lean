import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFactors
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.ZeroBackgroundSpec

open ShiftLimits.ProcessSpec
open EntropySpec (processEntropy)

noncomputable section

/-- One Haar profinite integer supplies all residue sites. -/
def profiniteResiduePath (z : ResidueSpec.ProfiniteInt) : Path ResidueSpec.ProfiniteInt :=
  fun h => ResidueSpec.translate h z

def profiniteResidueLaw : ProcessLaw ResidueSpec.ProfiniteInt :=
  ProbabilityMeasure.map (⟨ResidueSpec.residueHaar, inferInstance⟩ : ProbabilityMeasure ResidueSpec.ProfiniteInt)
    profiniteResiduePath

abbrev profiniteResiduePathType := type_of% @profiniteResiduePath
abbrev profiniteResidueLawType := type_of% @profiniteResidueLaw

def profiniteResidueStationaryStatement : Prop :=
  Stationary profiniteResidueLaw

def profiniteResidueEntropyZeroStatement : Prop :=
  processEntropy profiniteResidueLaw = 0

/-- The value held constant may have any law, including a nonatomic law. -/
def constantPathEntropyZeroStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E),
    processEntropy (ν.map (fun z : E => fun _ : ℤ => z)) = 0

/-- A single coefficient vector in radians represents all sites of each path. -/
def polynomialRadiansEntropyZeroStatement : Prop :=
  ∀ (d : ℕ) (μ : ProcessLaw Circle), Stationary μ →
    (∀ᵐ x ∂(μ : Measure (Path Circle)), ∃ c : Fin (d + 1) → ℝ,
      ∀ h : ℤ, x h = Circle.exp (∑ j, c j * (h : ℝ) ^ (j : ℕ))) →
    processEntropy μ = 0

def fixedPhaseEntropyZeroStatement : Prop :=
  ∀ (t : ℝ) (η : Circle), processEntropy (PolynomialSpec.fixedPhaseLaw t η) = 0

def polynomialPhaseEntropyZeroStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β : ℝ), processEntropy (PolynomialSpec.polynomialPhaseLaw d β) = 0

/-- Covers the joint path itself by taking the identity, and all shift-equivariant
measurable observations. The only coupling hypothesis is stationarity. -/
def residuePhaseObservationEntropyZeroStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E]
    (μ : ProcessLaw (ResidueSpec.ProfiniteInt × Circle)), Stationary μ →
    firstProcessMarginal μ = profiniteResidueLaw →
    ((∃ (t : ℝ) (η : Circle), secondProcessMarginal μ = PolynomialSpec.fixedPhaseLaw t η) ∨
      (∃ (d : ShiftSpec.Positive) (β : ℝ),
        secondProcessMarginal μ = PolynomialSpec.polynomialPhaseLaw d β)) →
    ∀ f : Path (ResidueSpec.ProfiniteInt × Circle) → Path E, Measurable f →
      (∀ᵐ x ∂(μ : Measure (Path (ResidueSpec.ProfiniteInt × Circle))),
        f (shift x) = shift (f x)) →
      processEntropy (μ.map f) = 0

/-- In the canonical joint model the residue draw is independent of the phase
and its position. The position is held constant across all sites. -/
def markedResiduePhaseEntropyZeroStatement : Prop :=
  ∀ ν : ProbabilityMeasure (ℝ × Path Circle),
    ((∃ (t : ℝ) (η : Circle), ν = PolynomialSpec.fixedPhasePositionLaw t η) ∨
      (∃ (d : ShiftSpec.Positive) (β : ℝ), ν = PolynomialSpec.polynomialPhasePositionLaw d β)) →
    let input : ProbabilityMeasure (ResidueSpec.ProfiniteInt × (ℝ × Path Circle)) :=
      ⟨ResidueSpec.residueHaar.prod (ν : Measure (ℝ × Path Circle)), inferInstance⟩
    let μ := input.map (fun x => fun h : ℤ => ((profiniteResiduePath x.1 h, x.2.2 h), x.2.1))
    Stationary μ ∧ processEntropy μ = 0

end
end ComplexShiftLimits.ZeroBackgroundSpec
