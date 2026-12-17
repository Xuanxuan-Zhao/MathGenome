import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FourierTests

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ReadPhaseSpec

open ShiftSpec ResidueSpec DecisionDataSpec PhaseModelSpec

noncomputable section

abbrev ResiduePhaseLaw := ProbabilityMeasure (ProfiniteInt × Path Circle)

/-- Retain the actual starting residue and the entire phase word. -/
def residuePhaseMarginal (μ : MarkedLaw Circle) : ResiduePhaseLaw :=
  μ.map (fun x => (x.1, x.2.2))

def residuePhaseEmpirical (f : Phase) (N : Positive) : ResiduePhaseLaw :=
  residuePhaseMarginal (markedEmpiricalLaw f.circleExtend N)

/-- The test on the fiber of one finite quotient of the actual residue. -/
def residuePhaseMoment (μ : ResiduePhaseLaw) (q : Positive) (r : ZMod (q : ℕ))
    (H : Finset ℤ) (a : ℤ → ℤ) : ℂ :=
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  ∫ x : ProfiniteInt × Path Circle, if residue (q : ℕ) x.1 = r then
    FourierTestsSpec.cylinderMonomial H a x.2 else 0 ∂(μ : Measure _)

/-- The Haar branch, or the independent root lift of the prediction at the
least positive decided power, retaining its residue. -/
def IsReadPhasePrediction (f : Phase) (N : ℕ → Positive) (μ : ResiduePhaseLaw) : Prop :=
  (decidedPowers f N = ∅ ∧ μ = residuePhaseMarginal (phaseModelMarkedLaw .haar)) ∨
  ∃ (hne : (decidedPowers f N).Nonempty) (a : PoweredDecisionData)
    (ρ : {ρ : ProbabilityMeasure Circle // IsDecisionNoiseLaw a ρ}),
    IsPoweredDecisionData (f ^ (firstDecidedPower f N hne : ℕ)) N a ∧
      μ = residuePhaseMarginal
        (liftMarkedPhase (firstDecidedPower f N hne) (predictedPoweredMarkedLaw a ρ))

def poweredDecisionLimitStatement : Prop :=
  ∀ (v : Phase) (N : ℕ → Positive) (a : PoweredDecisionData), IsPoweredDecisionData v N a →
    (∃ ρ : ProbabilityMeasure Circle, IsDecisionNoiseLaw a ρ) ∧
    ∀ ρ : {ρ : ProbabilityMeasure Circle // IsDecisionNoiseLaw a ρ},
      IsMarkedShiftLimitAlong (fun _ => v.circleExtend) N (predictedPoweredMarkedLaw a ρ)

def offSubgroupStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive), IsSimultaneousPowerDecision f N →
    ∀ (q : Positive) (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ),
      (∃ h ∈ H, a h ∉ signedDecidedPowers f N) →
      Tendsto (fun j => residuePhaseMoment (residuePhaseEmpirical f (N j)) q r H a)
        atTop (𝓝 0)

def decidedPhaseLimitStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive), IsSimultaneousPowerDecision f N →
    (∃ μ, IsReadPhasePrediction f N μ) ∧
      ∀ μ, IsReadPhasePrediction f N μ →
        Tendsto (fun j => residuePhaseEmpirical f (N j)) atTop (𝓝 μ)

/-- The prescription gives exactly the subsequential limits on the prescribed
cutoffs, both with the actual residue and after forgetting it. -/
def prescribedPhaseLimitsStatement : Prop :=
  ∀ (f : Phase) (N : ℕ → Positive), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ μ : ResiduePhaseLaw,
      (∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun j => residuePhaseEmpirical f (N (s j))) atTop (𝓝 μ)) ↔
      (∃ s : ℕ → ℕ, StrictMono s ∧ IsSimultaneousPowerDecision f (N ∘ s) ∧
        IsReadPhasePrediction f (N ∘ s) μ)) ∧
    (∀ ν : ProcessLaw Circle,
      (∃ s : ℕ → ℕ, StrictMono s ∧
        IsOrdinaryShiftLimitAlong (fun n => f (n : ℕ)) (N ∘ s) ν) ↔
      (∃ (s : ℕ → ℕ) (μ : ResiduePhaseLaw),
        StrictMono s ∧ IsSimultaneousPowerDecision f (N ∘ s) ∧
          IsReadPhasePrediction f (N ∘ s) μ ∧
          ν = μ.map Prod.snd))

end
end ComplexShiftLimits.ReadPhaseSpec
