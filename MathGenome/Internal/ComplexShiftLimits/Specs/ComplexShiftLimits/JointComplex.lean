import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskedClassification
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorObservable
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VectorEquivalence
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointErgodic
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FiniteInvariant

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace ComplexShiftLimits.JointComplexSpec

open ShiftSpec JointMaskedSpec VectorObservableSpec VectorEquivalenceSpec
open MaskedClassificationSpec MaskedNecessitySpec MaskedKernelSpec
open ErgodicComponents.Specs (GeneratesInvariant componentDistributionValue hasAtomValue)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

noncomputable section

/-- The observation conditioned on its leading vector, with all masks and lift tags. -/
def frozenDisintegrationStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l),
    ∃ K : Kernel (NoiseSpec.Torus (b + l)) (Path (Fin s → ℂ)),
      IsMarkovKernel K ∧
      (∀ T, K T = (frozenLaw d T : Measure (Path (Fin s → ℂ)))) ∧
      (jointLaw d : Measure (Sample s b l)).map (topVector d) =
        JointErgodicSpec.topLaw d.phase ∧
      Disintegrates (jointLaw d : Measure (Sample s b l)) (topVector d) observation K

def frozenMaskedErgodicStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    ∀ᵐ T ∂JointErgodicSpec.topLaw d.phase, Ergodic shift (frozenLaw d T : Measure (Path (Fin s → ℂ)))

def invariantStatement : Prop :=
  ∀ {s b l : ℕ} (d : JointMaskedModelData s b l), IsAdmissibleJointMaskedModel d →
    let P : Measure (Sample s b l) := jointLaw d
    let μ : Measure (Path (Fin s → ℂ)) := jointMaskedLaw d
    Set.Finite (ambiguityGroup d : Set (NoiseSpec.Torus (b + l))) ∧
    ∃ g : Path (Fin s → ℂ) → TopQuotient d, Measurable g ∧
      quotientTop d =ᵐ[P] g ∘ observation ∧
      GeneratesInvariant μ shift g ∧
      μ.map g = (JointErgodicSpec.topLaw d.phase).map QuotientGroup.mk ∧
      (Ergodic shift μ ↔ l = 0 ∧ ∀ i, d.phase.t i = 0) ∧
      (¬ (l = 0 ∧ ∀ i, d.phase.t i = 0) →
        (∀ q, μ.map g {q} = 0) ∧
        ∀ {V : Type} [MeasurableSpace V] (v : Path (Fin s → ℂ) → V)
          (κ : Kernel V (Path (Fin s → ℂ))) [IsMarkovKernel κ],
          AEMeasurable v μ → Disintegrates μ v id κ →
          ¬ hasAtomValue shift (componentDistributionValue μ v κ))

/-- Restore arbitrary zero coordinates in their original positions. The same
observable label and its law describe the invariant field of the full word. -/
def restoredInvariantStatement : Prop :=
  ∀ {s k b l : ℕ} {X : ProcessLaw (Fin s → ℂ)} (e : Fin k ≃ Retained X)
    (d : JointMaskedModelData k b l), IsAdmissibleJointMaskedModel d →
    (jointMaskedLaw d).map (restoreMaskedWord e) = X →
    let μ : Measure (Path (Fin s → ℂ)) := X
    ∃ g : Path (Fin s → ℂ) → TopQuotient d, Measurable g ∧
      GeneratesInvariant μ shift g ∧
      μ.map g = (JointErgodicSpec.topLaw d.phase).map QuotientGroup.mk ∧
      (Ergodic shift μ ↔ l = 0 ∧ ∀ i, d.phase.t i = 0) ∧
      (¬ (l = 0 ∧ ∀ i, d.phase.t i = 0) →
        (∀ q, μ.map g {q} = 0) ∧
        ∀ {V : Type} [MeasurableSpace V] (v : Path (Fin s → ℂ) → V)
          (κ : Kernel V (Path (Fin s → ℂ))) [IsMarkovKernel κ],
          AEMeasurable v μ → Disintegrates μ v id κ →
          ¬ hasAtomValue shift (componentDistributionValue μ v κ))

def classificationAndPredictionStatement : Prop :=
  maskedClassificationStatement ∧ realizeRestoredJointMaskedAlongStatement ∧
    zeroMaskedClassificationStatement ∧ liveFourierStatement ∧
    determinedByLiveFourierStatement ∧ recoveryHypothesesStatement ∧
    recoveryStatement ∧ conditionalPathStatement ∧ entropyStatement ∧ observableQuotientStatement

def jointComplexStatement : Prop :=
  classificationAndPredictionStatement ∧ invariantStatement ∧ restoredInvariantStatement

end
end ComplexShiftLimits.JointComplexSpec
