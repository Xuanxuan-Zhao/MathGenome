import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalComparison

open MeasureTheory

namespace ComplexShiftLimits.FrozenExclusionSpec

open ShiftSpec ResidueSpec RadialSpec ComplexModelSpec FrozenDataSpec
open LeadingErgodicSpec (AdmissibleTop modelTopLaw)
open CosetTestSpec (comparisonModulus)

noncomputable section

/-- Freezing the leading phase preserves ergodicity at every infinite-order
label in positive degree and at every label in degree zero. -/
def frozenErgodicStatement : Prop :=
  ∀ B a ℓ r χ w k τ ρ,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    AdmissibleTop k τ →
    Ergodic shift (frozenComplexLaw B a ℓ r χ w k τ ρ : Measure (Path ℂ))

/-- Equality with an admissible list member forces the same root order, zero
fixed frequency and point noise. In positive degree the leading coefficient
must also satisfy the indicated power constraint. -/
def frozenListComparisonStatement : Prop :=
  ∀ B a ℓ r χ w k τ ρ c,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    AdmissibleTop k τ → IsAdmissibleComplexModel c →
    frozenComplexLaw B a ℓ r χ w k τ ρ = complexModelLaw c →
    ∃ (b : RadialLogWeights B) (s : ℝ) (ψ : ModelCharacter) (u : Phase) (η : Circle),
      c = .nonzero B b s (.fixed r ψ u 0 η) ∧
      (∃ v : Circle, ρ = pointNoise v) ∧
      (0 < k → τ ^ ((comparisonModulus B k χ ψ).val ^ k) = 1)

/-- Positive-degree canonical components almost surely lie outside the
complete-multiplicativity model list. -/
def positiveDegreeExclusionStatement : Prop :=
  ∀ B a ℓ r χ w (m : TopLawSpec.PhaseModel) ρ,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    0 < m.degree →
    ∀ᵐ τ ∂modelTopLaw m, ∀ c, IsAdmissibleComplexModel c →
      frozenComplexLaw B a ℓ r χ w m.degree τ ρ ≠ complexModelLaw c

/-- With nonpoint normalized noise the canonical degree-zero models are
outside the list for every label, hence also almost surely. -/
def nonpointExclusionStatement : Prop :=
  ∀ B a ℓ r χ w ρ,
    AdmissibleRadial B a → AdmissiblePhase w → NoiseSpec.stabilizer ρ = {1} →
    (∀ v, ρ ≠ pointNoise v) →
    ∀ τ c, IsAdmissibleComplexModel c →
      frozenComplexLaw B a ℓ r χ w 0 τ ρ ≠ complexModelLaw c

end

end ComplexShiftLimits.FrozenExclusionSpec
