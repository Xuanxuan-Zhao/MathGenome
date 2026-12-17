import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract

open Filter MeasureTheory
open scoped Topology BigOperators

set_option synthInstance.maxSize 1024

namespace ArithmeticShiftLaws.StabilizeSpec

open CharacterDataSpec
noncomputable section

/-- A common prefix draw records the background and both phase paths, with the prescribed
observations evaluated at that same draw. -/
abbrev JointPoint (I J E : Type*) :=
  BackgroundSpec.Point J × ((ℤ → I → Circle) × (ℤ → J → Circle)) × E

def jointSampleLaw {I J E : Type*} [MeasurableSpace E]
    (N : ℕ+) (f : I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (d : J → CharacterComparison) (j : ℕ) (obs : ℕ → E) :
    ProbabilityMeasure (JointPoint I J E) :=
  (ShiftLimits.ProcessSpec.uniformPrefix N).map fun n : ℕ =>
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / ((N : ℕ) : ℝ),
        fun h i => BackgroundSpec.frequencyPhase ((d i).frequency j) ((n : ℤ) + h)),
      ((fun h i => CoreSpec.signedExtension 1 (fun k => f i k) ((n : ℤ) + h)),
        (fun h i => CoreSpec.signedExtension 1
          (fun k => residualPhase (d i) (fun _ => characterMonomial f (a i)) j k)
          ((n : ℤ) + h))),
      obs n)

def HasResidualBounds (N : ℕ → ℕ+) (g : ℕ → CoreSpec.CompletePhase) : Prop :=
  (∀ p : Nat.Primes, Tendsto (fun j => g j p.val) atTop (𝓝 1)) ∧
  ∃ B : ℝ, ∀ j, CharacterPhaseSpec.primeDistance (N j) (fun n => g j n) (fun _ => 1) ≤ B

abbrev jointSampleLawType := type_of% @jointSampleLaw
abbrev HasResidualBoundsType := type_of% @HasResidualBounds

def stabilizeComparisonTestsStatement : Prop :=
  ∀ {I : Type*} [Countable I] (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StabilizedComparisonTests (N ∘ φ) (f ∘ φ)

def stabilizedTestsSubsequenceStatement : Prop :=
  ∀ {I : Type*} (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase) (φ : ℕ → ℕ),
    StabilizedComparisonTests N f → StrictMono φ →
      StabilizedComparisonTests (N ∘ φ) (f ∘ φ) ∧
      admissibleExponents (N ∘ φ) (f ∘ φ) = admissibleExponents N f

def admissibleSubgroupStatement : Prop :=
  ∀ {I : Type*} (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase),
    ∃ Γ : AddSubgroup (CharacterExponent I), (Γ : Set _) = admissibleExponents N f

def comparisonResidualBoundsStatement : Prop :=
  ∀ {J : Type*} (N : ℕ → ℕ+) (f : ℕ → J → CoreSpec.CompletePhase)
    (d : J → CharacterComparison),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, IsCharacterComparisonAlong N (fun j => f j i) (d i)) →
    (∀ i, Summable (fun p : Nat.Primes => characterPrimeAngle (d i).limitPhase p ^ 2 /
      (p.val : ℝ))) ∧
    ∀ u : CharacterExponent J, HasResidualBounds N
      (fun j => characterMonomial (fun i => residualPhase (d i) (fun k => f k i) j) u)

def extractCharacterComparisonsStatement : Prop :=
  ∀ {I J E : Type*} [Countable I] [Countable J] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ℕ+) (f : ℕ → I → CoreSpec.CompletePhase) (a : J → CharacterExponent I)
    (obs : ℕ → ℕ → E) (ρ : ProbabilityMeasure E),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    StabilizedComparisonTests N f → (∀ i, a i ∈ admissibleExponents N f) →
    Tendsto (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (obs j)) atTop (𝓝 ρ) →
    ∃ (φ : ℕ → ℕ) (d : J → CharacterComparison) (c : J → Circle) (m : J → ℂ)
      (μ : ProbabilityMeasure (JointPoint I J E)),
      StrictMono φ ∧
      IsCharacterComparisonFamily (N ∘ φ) (f ∘ φ) a d ∧
      (∀ i, HasCharacterCentreLimit (N ∘ φ) (d i) (c i) ∧
        HasResidualMeanLimit (N ∘ φ) (d i) (fun j => characterMonomial (f (φ j)) (a i))
          (m i) ∧ (a i = 0 → c i = 1 ∧ m i = 1)) ∧
      Tendsto (fun j => jointSampleLaw (N (φ j)) (f (φ j)) a d j (obs (φ j))) atTop (𝓝 μ) ∧
      μ.map (fun x => x.2.2) = ρ ∧
      BackgroundSpec.IsBackgroundLimitAlong (N ∘ φ) (fun j i => (d i).frequency j)
        (μ.map Prod.fst) ∧
      ∃ ν : ProbabilityMeasure (J → Circle),
        ν = μ.map (fun x => x.2.1.2 0) ∧
        ∀ u : CharacterExponent J,
          Tendsto (fun j =>
            (∑ k ∈ Finset.Icc 1 (N (φ j) : ℕ),
              CoreSpec.dirichletConvolution CoreSpec.moebius
                (fun n => ((characterMonomial
                  (fun i => residualPhase (d i) (fun k => characterMonomial (f (φ k)) (a i))
                    j n) u : Circle) : ℂ)) k * (↑((N (φ j) : ℕ) / k) : ℂ)) / ((N (φ j) : ℕ) : ℂ))
            atTop (𝓝 (∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(ν : Measure (J → Circle))))

/-- In the finite-dimensional prescription the residual law is determined by its moments. -/
def finiteResidualLawUniqueStatement : Prop :=
  ∀ {J : Type*} [Fintype J] (μ ν : ProbabilityMeasure (J → Circle)),
    (∀ u : CharacterExponent J,
      (∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(μ : Measure (J → Circle))) =
      ∫ z, (↑(characterMonomial z u : Circle) : ℂ) ∂(ν : Measure (J → Circle))) →
    μ = ν

end
end ArithmeticShiftLaws.StabilizeSpec
