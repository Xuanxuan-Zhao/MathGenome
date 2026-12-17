import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealizationInput
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SamplerApprox

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.RealizeSpec

noncomputable section
set_option synthInstance.maxSize 256
local instance : SecondCountableTopology Circle :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))

/-- The same uniform prefix draw records the original marked background and the
two-sided path of the realizing row. -/
def realizationEmpiricalLaw {I : Type} {r : ℕ} (N : ℕ+) (t : I → ℝ)
    (d : Fin r → ℂ) (X : ℕ → (Fin r → ℂ)) : ModelSpec.JointLaw I (Fin r → ℂ) :=
  (ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
    (fun z => ((fun i => BackgroundSpec.frequencyPhase (t i) z),
      CoreSpec.signedExtension d X z)) N).map
    (fun x => ((x.1, x.2.1, fun h => (x.2.2 h).1), fun h => (x.2.2 h).2))

/-- Every prescribed sampling law is a shift limit of deterministic rows in the
phase approximation class, along a subsequence of the given background cutoffs. -/
def deterministicRealizationStatement : Prop :=
  ∀ {I : Type} [Countable I] (r : ℕ) (N : ℕ → ℕ+) (t : ℕ → I → ℝ)
    (μ : BackgroundSpec.Law I)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure (Fin r → ℂ))
    (joint : ModelSpec.JointLaw I (Fin r → ℂ)) (d : Fin r → ℂ),
    BackgroundSpec.IsBackgroundLimitAlong N t μ →
    ModelSpec.isModelJoint μ κ joint →
    ∃ (φ : ℕ → ℕ) (X : ℕ → ℕ → (Fin r → ℂ))
      (_hφ : StrictMono φ) (hN : CoreSpec.IsCutoffSequence (fun j => (N (φ j) : ℕ))),
      PhaseClassSpec.InPhaseApproximationClass (fun j => (N (φ j) : ℕ)) hN X ∧
      Tendsto (fun j => realizationEmpiricalLaw (N (φ j)) (t (φ j)) d (X j))
        atTop (𝓝 joint) ∧
      ShiftLawSpec.IsOrdinaryShiftLimitAlong d X (N ∘ φ) (ModelSpec.observationLaw joint)

end

end ArithmeticShiftLaws.RealizeSpec
