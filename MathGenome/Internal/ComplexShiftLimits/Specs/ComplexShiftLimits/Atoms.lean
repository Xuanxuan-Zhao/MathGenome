import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ErgodicComponents

open Filter MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.AtomsSpec

open ShiftSpec (Path shift)
open ComplexModelSpec (ComplexModelData IsAdmissibleComplexModel complexModelLaw)
open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue hasAtomValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

/-- The branch classification and the atom dichotomy for the invariant
disintegration of each admissible complex model. -/
def atomsStatement : Prop :=
  ∀ c : ComplexModelData, IsAdmissibleComplexModel c →
    let μ : Measure (Path ℂ) := complexModelLaw c
    MeasurePreserving shift μ μ ∧
    (Ergodic shift μ ↔
      match c with
      | .zero | .nonzero _ _ _ .haar => True
      | .nonzero _ _ _ (.fixed _ _ _ t _) => t = 0
      | .nonzero _ _ _ (.moving ..) => False) ∧
    ∀ {V : Type} [MeasurableSpace V] [StandardBorelSpace V]
      (v : Path ℂ → V) (κ : Kernel V (Path ℂ)) [IsMarkovKernel κ],
      GeneratesInvariant μ shift v → Disintegrates μ v id κ →
      (hasAtomValue shift (componentDistributionValue μ v κ) ↔ Ergodic shift μ)

end ComplexShiftLimits.AtomsSpec
