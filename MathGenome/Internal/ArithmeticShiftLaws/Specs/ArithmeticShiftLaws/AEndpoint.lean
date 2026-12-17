import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AArrayData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedInverse
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ResidualMeans

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.AEndpointSpec

open CoreSpec AArrayDataSpec CharacterPhaseSpec APhaseEstimatesSpec

/-- The Core and companion positive-prefix sums use the same period and signed input. -/
def weightedCorrelation_eqStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → OrdinaryV89.ArithmeticSequence),
    weightedCorrelation N ψ h v =
      ComplexShiftLimits.Companion.ArrayDataSpec.weightedCorrelation N ψ h v

/-- A rejected summand has one zero factor, while its circle counterpart has
modulus at most one. The bound includes exponent zero and negative exponents. -/
def poweredEndpointBoundStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d) (h e : Fin k → ℤ)
    (f : Fin k → CompletePhase),
    ‖weightedPhaseCorrelation N (weightAt ψ) h (fun i => f i ^ e i) -
      ComplexShiftLimits.Companion.ArrayDataSpec.weightedCorrelation N ψ h
        (fun i n => ((f i ^ e i) n : ℂ))‖ ≤
      ((∑ i, (-h i).toNat : ℕ) : ℝ) / (N : ℝ)

def endpointBoundStatement : Prop :=
  ∀ {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d) (h : Fin k → ℤ)
    (f : Fin k → CompletePhase),
    ‖weightedPhaseCorrelation N (weightAt ψ) h f -
      ComplexShiftLimits.Companion.ArrayDataSpec.weightedCorrelation N ψ h
        (fun i n => (f i n : ℂ))‖ ≤
      ((∑ i, (-h i).toNat : ℕ) : ℝ) / (N : ℝ)

def rowConditions_iffStatement : Prop :=
  ∀ (N : ℕ → ℕ) (g : ℕ → CompletePhase),
    ShiftLimits.Phase.RowConditions N g ↔
      IsCutoffSequence N ∧
        (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 (1 : Circle))) ∧
        ∃ C : ℝ, ∀ j, primeDistance (N j) (fun n => g j n) (fun _ => 1) ≤ C

/-- The companion states the inverse conclusion with a primitive character
and its conductor. The circle formulation allows any bounded modulus. -/
def inverseEstimate_iffStatement : Prop :=
  PhaseInverseEstimate ↔
    ComplexShiftLimits.Companion.WeightedInverseSpec.weightedInverseStatement

def residualFactorization_iffStatement : Prop :=
  PhaseResidualFactorization ↔
    ComplexShiftLimits.ResidualMeansSpec.residualMeanFactorizationStatement

end ArithmeticShiftLaws.AEndpointSpec
