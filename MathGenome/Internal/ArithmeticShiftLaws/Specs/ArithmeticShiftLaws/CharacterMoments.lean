import Mathlib.Data.Finsupp.Encodable
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Inadmissible
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeCenter
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidualIID
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BackgroundEntropy
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CompletedLaws

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.CharacterMomentsSpec

open CharacterDataSpec
open APhaseEstimatesSpec (PhaseInverseEstimate PhaseResidualFactorization)
open ComplexShiftLimits.EntropySpec (completedField IsConditionalLaw finiteKernelProduct)

noncomputable section

/-- The comparisons chosen in the simultaneous extraction are indexed by the
stabilized admissible exponents. -/
abbrev Admissible {I : Type} (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase) :=
  ↥(admissibleExponents N f)

open Classical in
/-- The Fourier coefficient specified by the comparison data at one background site. -/
def coefficient {I : Type} {N : ℕ → ℕ+} {f : ℕ → I → CoreSpec.CompletePhase}
    (d : Admissible N f → CharacterComparison) (c : Admissible N f → Circle)
    (m : Admissible N f → ℂ) (a : CharacterExponent I)
    (s : BackgroundSpec.Site (Admissible N f)) : ℂ :=
  if ha : a ∈ admissibleExponents N f then
    m ⟨a, ha⟩ * (structuredCharacterValue (d ⟨a, ha⟩) (c ⟨a, ha⟩) s.1
      (s.2.2 ⟨a, ha⟩) : ℂ)
  else 0

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Mixed conditional moments and the common one-site conditional kernel for the
phase paths in a joint extraction. The field includes the complete background path. -/
def characterMomentsStatement : Prop :=
  ∀ {I E : Type} [Countable I] [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase)
    (d : Admissible N f → CharacterComparison)
    (c : Admissible N f → Circle) (m : Admissible N f → ℂ)
    (obs : ℕ → ℕ → E) (μ : ProbabilityMeasure (StabilizeSpec.JointPoint I (Admissible N f) E)),
    PhaseInverseEstimate → PhaseResidualFactorization →
    StabilizedComparisonTests N f →
    IsCharacterComparisonFamily N f Subtype.val d →
    (∀ i, HasCharacterCentreLimit N (d i) (c i) ∧
      HasResidualMeanLimit N (d i) (fun j => characterMonomial (f j) i.val) (m i)) →
    ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => StabilizeSpec.jointSampleLaw (N j) (f j) Subtype.val d j (obs j)) μ →
    let P : Measure (StabilizeSpec.JointPoint I (Admissible N f) E) := μ
    let B := completedField P (MeasurableSpace.comap Prod.fst inferInstance)
    let A := BackgroundSpec.expandBackground ∘
      (Prod.fst : StabilizeSpec.JointPoint I (Admissible N f) E → _)
    let F := fun (x : StabilizeSpec.JointPoint I (Admissible N f) E) h => x.2.1.1 h
    (∀ (k : ℕ) (h : Fin k → ℤ) (a : Fin k → CharacterExponent I), Function.Injective h →
      P.completion[(fun x => ∏ i, ((characterMonomial (F x (h i)) (a i) : Circle) : ℂ)) | B]
        =ᵐ[P.completion] fun x => ∏ i, coefficient d c m (a i) (A x (h i))) ∧
    ∃ K : BackgroundSpec.Site (Admissible N f) → ProbabilityMeasure (I → Circle),
      Measurable K ∧
      (∀ h, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi P B (fun x => F x h) (fun x => K (A x h))) ∧
      ∀ H : Finset ℤ, @IsConditionalLaw _ _ Prod.instMeasurableSpace MeasurableSpace.pi P B (fun x (h : H) => F x h)
        (finiteKernelProduct (fun x h => K (A x h)) H)

end
end ArithmeticShiftLaws.CharacterMomentsSpec
