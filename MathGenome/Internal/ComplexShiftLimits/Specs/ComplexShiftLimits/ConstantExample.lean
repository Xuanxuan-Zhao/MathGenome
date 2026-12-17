import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopMoments
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ErgodicComponents
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

namespace ComplexShiftLimits.ConstantExampleSpec

open ShiftSpec

noncomputable section

/-- The cutoffs are exactly the integer parts of exp(2πj). -/
def cutoff (j : ℕ) : Positive :=
  ⟨⌊Real.exp (2 * Real.pi * j)⌋₊, (Nat.one_le_floor_iff _).2 (by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity))⟩

def arithmeticFunction (n : Positive) : ℂ := (twist 1 (n : ℕ) : ℂ)

def constantPath (z : Circle) : Path ℂ := fun _ => (z : ℂ)

def frozenLaw (z : Circle) : ProcessLaw ℂ := diracProba (constantPath z)

/-- One uniform position supplies the same phase at all sites. -/
def randomConstant : ProcessLaw ℂ :=
  (TopMomentsSpec.fixedTopLaw 1 1).map constantPath

def limitStatement : Prop :=
  IsCompletelyMultiplicative arithmeticFunction ∧
    IsOrdinaryShiftLimitAlong arithmeticFunction cutoff randomConstant

def frozenErgodicStatement : Prop :=
  ∀ z : Circle, Ergodic shift (frozenLaw z : Measure (Path ℂ))

/-- Distribution of the frozen probability laws, with the weak Borel structure. -/
def componentDistribution : @Measure (ProcessLaw ℂ) (borel (ProcessLaw ℂ)) :=
  @Measure.map Circle (ProcessLaw ℂ) inferInstance (borel (ProcessLaw ℂ))
    frozenLaw (TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle)

/-- The time-zero value generates the invariant field of the random constant.
Its conditional laws are the frozen Dirac laws, with diffuse distribution. -/
def decompositionStatement : Prop :=
  let μ : Measure (Path ℂ) := randomConstant
  let v : Path ℂ → ℂ := fun x => x 0
  MeasurePreserving shift μ μ ∧
  ∃ (κ : Kernel ℂ (Path ℂ)) (_ : IsMarkovKernel κ),
    ErgodicComponents.Specs.GeneratesInvariant μ shift v ∧
    OrdinaryV89.ApDisintegration.Specs.Disintegrates μ v id κ ∧
    (∀ z : Circle, κ (z : ℂ) = (frozenLaw z : Measure (Path ℂ))) ∧
    (letI : MeasurableSpace (ProcessLaw ℂ) := borel (ProcessLaw ℂ)
     componentDistribution =
       @Measure.map (Path ℂ) (ProcessLaw ℂ) inferInstance (borel (ProcessLaw ℂ))
         (fun x => ⟨κ (v x), inferInstance⟩) μ ∧
     ∀ ν : ProcessLaw ℂ, componentDistribution {ν} = 0)

def realizableStatement : Prop :=
  ∀ z : Circle,
    (∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsCompletelyMultiplicative f ∧ IsOrdinaryShiftLimitAlong f N (frozenLaw z)) ↔ z = 1

def almostNoneStatement : Prop :=
  ∀ᵐ z ∂(TopMomentsSpec.fixedTopLaw 1 1 : Measure Circle),
    ¬ ∃ (f : Positive → ℂ) (N : ℕ → Positive),
      IsCompletelyMultiplicative f ∧ IsOrdinaryShiftLimitAlong f N (frozenLaw z)

end
end ComplexShiftLimits.ConstantExampleSpec
