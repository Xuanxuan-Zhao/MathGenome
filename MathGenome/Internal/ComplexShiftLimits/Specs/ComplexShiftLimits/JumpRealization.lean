import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JumpStage
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiftRealization
import Mathlib.Probability.ProductMeasure

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators

namespace ComplexShiftLimits.JumpRealizationSpec

noncomputable section

/-- Product of the first `n` marks, where `n` has the independent Poisson law. -/
def compoundPoisson (rate : ℝ≥0) (marks : ProbabilityMeasure Circle) :
    ProbabilityMeasure Circle :=
  let μ : ProbabilityMeasure (ℕ × (ℕ → Circle)) :=
    ⟨(poissonMeasure rate).prod (Measure.infinitePi fun _ : ℕ => (marks : Measure Circle)),
      inferInstance⟩
  μ.map fun x => ∏ j ∈ Finset.range x.1, x.2 j

/-- The law of the product of finitely many angles with independent Poisson counts. -/
def finiteJumpLaw {ι : Type} [Fintype ι] (u : ι → ℝ) (b : ι → ℝ≥0) :
    ProbabilityMeasure Circle :=
  let μ : ProbabilityMeasure (ι → ℕ) :=
    ⟨Measure.pi fun i => poissonMeasure (b i), inferInstance⟩
  μ.map fun x => Circle.exp (∑ i, u i * (x i : ℝ))

def finiteJumpNoise : Set (ProbabilityMeasure Circle) :=
  {ρ | ∃ (k : ℕ) (u : Fin k → ℝ) (b : Fin k → ℝ≥0), ρ = finiteJumpLaw u b}

def compoundPoissonNoise : Set (ProbabilityMeasure Circle) :=
  {ρ | ∃ (rate : ℝ≥0) (marks : ProbabilityMeasure Circle), ρ = compoundPoisson rate marks}

def compoundPoissonApproximationStatement : Prop :=
  compoundPoissonNoise ⊆ closure finiteJumpNoise

/-- Joint realization includes the original residues and the same rescaled
position used by the polynomial model. The finitely prescribed data are prime
values of the final function, with the powered construction using their powers. -/
def RealizesMoving (ρ : ProbabilityMeasure Circle) : Prop :=
  ∀ (r d : ShiftSpec.Positive) (β : ℝ) (χ : ResidueSpec.ModelCharacter)
    (w : ShiftSpec.Phase), ResidueSpec.AdmissiblePhase w →
    ∀ (B₀ : ℕ) (old : ℕ → Circle) (S : Set ShiftSpec.Positive),
      (∀ B : ℕ, ∃ N ∈ S, B < (N : ℕ)) →
      ∃ (f : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive),
        (∀ p : ℕ, p.Prime → p ≤ B₀ → f p = old p) ∧
        (∀ j, N j ∈ S) ∧ StrictMono N ∧
        ShiftSpec.IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
          (PhaseModelSpec.phaseModelMarkedLaw (.moving r χ w d β ρ))

def finiteJumpRealizationStatement : Prop :=
  ∀ ρ ∈ closure finiteJumpNoise, RealizesMoving ρ

def jumpRealizationStatement : Prop :=
  ∀ ρ ∈ closure compoundPoissonNoise, ∀ c : Circle, RealizesMoving (NoiseSpec.rotateLaw c ρ)

end

end ComplexShiftLimits.JumpRealizationSpec
