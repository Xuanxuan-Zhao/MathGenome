import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitApprox
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UniformStreams
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Disjoint

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.UniformBitsSpec

open ShiftLimits.ProcessSpec (Path ProcessLaw iid firstProcessMarginal secondProcessMarginal)
open Specs.OrdinaryV89.ApSampling (unitLaw)

noncomputable section

/-- Lebesgue probability on the unit interval, viewed as a real law. -/
def uniformLetter : ProbabilityMeasure ℝ :=
  ⟨unitLaw, ⟨by simp [unitLaw, Measure.restrict_apply]⟩⟩

/-- The full sequence of path laws of the deterministic prime-band binary rows. -/
def binaryRowLimitStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (J : ℕ → ℕ) (d : ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → Tendsto J atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong d
      (fun j => BitDataSpec.binaryRow (N j) (J j)) N (iid uniformLetter)

/-- Joint convergence using the same prefix centre at each cutoff.
The limit, under the path projections, is the product of the two path laws. -/
def binaryRowJointLimitStatement : Prop :=
  ∀ {A : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → ℕ+) (J : ℕ → ℕ) (d : ℝ) (a : A) (rows : ℕ → ℕ → A)
    (ρ : ProcessLaw A),
    Tendsto J atTop atTop →
    ShiftLawSpec.IsOrdinaryShiftLimitAlong a rows N ρ →
    ComplexShiftLimits.EntropySpec.processEntropy ρ = 0 →
    ∃ μ : ProcessLaw (ℝ × A),
      ShiftLawSpec.IsOrdinaryShiftLimitAlong (d, a)
        (fun j n => (BitDataSpec.binaryRow (N j) (J j) n, rows j n)) N μ ∧
      firstProcessMarginal μ = iid uniformLetter ∧ secondProcessMarginal μ = ρ ∧
      (μ : Measure (Path (ℝ × A))).map
        (fun x => ((fun h => (x h).1), (fun h => (x h).2))) =
        (iid uniformLetter : Measure (Path ℝ)).prod (ρ : Measure (Path A))

/-- Phase approximation for every continuous scalar test on the closed interval. -/
def binaryRowPAStatement : Prop :=
  BitApproxSpec.binaryRow_tests_phaseApproximableStatement

end

end ArithmeticShiftLaws.UniformBitsSpec
