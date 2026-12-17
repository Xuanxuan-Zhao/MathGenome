import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NecessityD
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Realize

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.ClassificationDSpec

/-- Theorem D. Necessity retains any prescribed residue-position marked limit.
The converse recovers the entire prescribed joint law, including its background,
along a subsequence of the cutoffs specifying that background. -/
def classificationDStatement : Prop :=
  NecessityDSpec.ordinaryNecessityStatement ∧
  NecessityDSpec.markedNecessityStatement ∧
  ∀ {I : Type} [Countable I] (r : ℕ) (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure (Fin r → ℂ))
    (joint : ModelSpec.JointLaw I (Fin r → ℂ)) (d : Fin r → ℂ),
    BackgroundSpec.IsBackgroundLimitAlong N t μ →
    ModelSpec.isModelJoint μ κ joint →
    ∃ (φ : ℕ → ℕ) (X : ℕ → ℕ → Fin r → ℂ),
      StrictMono φ ∧
      ∃ hN : CoreSpec.IsCutoffSequence (fun j => (N (φ j) : ℕ)),
        PhaseClassSpec.InPhaseApproximationClass (fun j => (N (φ j) : ℕ)) hN X ∧
        ShiftLawSpec.IsPrefixLimitAlong (N ∘ φ)
          (fun j => NecessityDSpec.empiricalJoint d (X j) (N (φ j)) (t (φ j))) joint ∧
        ShiftLawSpec.IsOrdinaryShiftLimitAlong d X (N ∘ φ)
          (ModelSpec.observationLaw joint)

end ArithmeticShiftLaws.ClassificationDSpec
