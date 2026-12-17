import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Drift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralAdmissibility
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralModulus

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.GeneralRadiusSpec

open ShiftSpec GeneralModulusSpec PowerCorrectionSpec

/-- The canonical data of any nonzero finite limit satisfy radial admissibility. -/
def admissibilityStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsOrdinaryShiftLimitAlong f N μ →
    μ ≠ BadPrimesSpec.zeroLaw → f 1 = 1 ∧ admissibleModulus f

/-- Joint all-cutoff convergence of the correction, normalized modulus and live
indicator with the actual profinite residue. -/
def fullLimitStatement : Prop := GeneralModulusSpec.fullLimitStatement

/-- Adjoin all three observations to any convergent law retaining the actual residues. -/
def adjoinStatement : Prop := GeneralModulusSpec.adjoinStatement

/-- Every joint limit retaining the actual residues has the prescribed observations. -/
def identifyStatement : Prop := GeneralModulusSpec.identifyStatement

/-- The real centre converges to a finite value along the given cutoffs of a
nonzero finite ordinary shift limit. -/
def finiteDriftStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (μ : ProcessLaw ℂ),
    IsMultiplicative f → IsOrdinaryShiftLimitAlong f N μ →
    μ ≠ BadPrimesSpec.zeroLaw →
    ∃! ℓ : ℝ, Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N j))
      atTop (𝓝 ℓ)

end ComplexShiftLimits.GeneralRadiusSpec
