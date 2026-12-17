import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedEigenvalues

open MeasureTheory

namespace ComplexShiftLimits.GlobalEigenvaluesSpec

open AbstractMaskSpec ComplexAsMaskSpec ComplexModelSpec FixedEigenvaluesSpec
open PhaseModelSpec RadialSpec ShiftSpec SpectralDataSpec

/-- A multiplier of the unconditioned law occurs with positive probability
in the family of laws with the leading coefficient frozen. -/
def positiveFrozenSpectrumStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
      (τ : ProbabilityMeasure Circle) (lam : ℂ),
    IsShiftEigenvalue (maskLaw M r ρ k τ : Measure (Path ℂ)) lam →
    0 < (τ : Measure Circle)
      {t | IsShiftEigenvalue (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) lam}

/-- The spectrum on the unconditioned observation space, for all admissible
parameters. The rooted branches keep exactly the zero-exponent characters
of the frozen spectrum. -/
def globalSpectrumStatement : Prop :=
  ∀ (c : ComplexModelData), IsAdmissibleComplexModel c → ∀ lam : ℂ,
    IsShiftEigenvalue (complexModelLaw c : Measure (Path ℂ)) lam ↔
    match c with
    | .zero => lam = 1
    | .nonzero _ a _ phase =>
      ∃ ω : ResidueCharacter a phase,
        phaseCondition ω 0 ∧ lam = (ω.val 1 : ℂ)

/-- Every unconditioned eigenvalue is the complex image of a torsion
element of the circle. -/
def globalTorsionStatement : Prop :=
  ∀ (c : ComplexModelData), IsAdmissibleComplexModel c → ∀ lam : ℂ,
    IsShiftEigenvalue (complexModelLaw c : Measure (Path ℂ)) lam →
    ∃ z : Circle, IsOfFinOrder z ∧ lam = (z : ℂ)

end ComplexShiftLimits.GlobalEigenvaluesSpec
