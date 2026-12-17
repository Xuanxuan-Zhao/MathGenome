import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ArithmeticExtraction
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterMoments
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Model

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.NecessityDSpec

open ShiftLawSpec
open APhaseEstimatesSpec (PhaseInverseEstimate PhaseResidualFactorization)
open ComplexShiftLimits.EntropySpec (completedField IsConditionalLaw)
open ShiftLimits.ProcessSpec (shiftedRow uniformPrefix)

noncomputable section

/-- Background and observations are sampled at the same centre. -/
def empiricalJoint {I : Type} {r : ℕ} (d : Fin r → ℂ) (X : ℕ → Fin r → ℂ)
    (N : ℕ+) (t : I → ℝ) : ModelSpec.JointLaw I (Fin r → ℂ) :=
  (uniformPrefix N).map fun n : ℕ =>
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
      fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
      shiftedRow (CoreSpec.signedExtension d X) n)

/-- An extension of the given shift law on one common subsequence of the original row. -/
def sampledExtension {r : ℕ} (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ)
    (N : ℕ → ℕ+) (ν : MarkedLaw (Fin r → ℂ)) : Prop :=
  ∃ (I : Type) (_ : Countable I) (φ : ℕ → ℕ) (t : ℕ → I → ℝ)
    (κ : BackgroundSpec.Site I → ProbabilityMeasure (Fin r → ℂ))
    (joint : ModelSpec.JointLaw I (Fin r → ℂ)),
    StrictMono φ ∧ BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) t ∧
    IsPrefixLimitAlong (N ∘ φ) (fun j => empiricalJoint d (X (φ j)) (N (φ j)) (t j)) joint ∧
    joint.map (fun x => (x.1.1, x.1.2.1, x.2)) = ν ∧
    ModelSpec.isModelJoint (joint.map Prod.fst) κ joint ∧
    ∀ h, IsConditionalLaw (joint : Measure (BackgroundSpec.Point I × Path (Fin r → ℂ))) (completedField (joint : Measure (BackgroundSpec.Point I × Path (Fin r → ℂ)))
      (MeasurableSpace.comap Prod.fst inferInstance))
      (fun x => x.2 h) (fun x => ModelSpec.siteLaws κ x.1 h)

/-- The forward implication of D for a prescribed joint limit with residue and position. -/
def markedNecessityStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ν : MarkedLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsMarkedShiftLimit d X N ν → sampledExtension d X N ν

/-- Every prescribed ordinary shift limit admits such an extension. -/
def ordinaryNecessityStatement : Prop :=
  PhaseInverseEstimate → PhaseResidualFactorization →
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ν : ProcessLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsOrdinaryShiftLimit d X N ν →
    ∃ ν' : MarkedLaw (Fin r → ℂ), ν'.map (fun x => x.2.2) = ν ∧ sampledExtension d X N ν'

end
end ArithmeticShiftLaws.NecessityDSpec
