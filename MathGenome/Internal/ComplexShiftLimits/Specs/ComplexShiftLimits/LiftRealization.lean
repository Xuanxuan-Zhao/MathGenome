import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RandomRoots
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.LiftRealizationSpec

noncomputable section

/-- All marked limits of the powered function are lifted on their original cutoffs. -/
def LiftsEveryMarkedLimit (r : ℕ+) (F f : ShiftSpec.Phase) : Prop :=
  (∀ n : ℕ, f n ^ (r : ℕ) = F n) ∧
  ∀ (N : ℕ → ℕ+) (μ : ShiftSpec.MarkedLaw Circle),
    ShiftSpec.IsMarkedShiftLimitAlong (fun _ => F.circleExtend) N μ →
    ShiftSpec.IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
      (PhaseModelSpec.liftMarkedPhase r μ)

def almostSureLiftStatement : Prop :=
  ∀ (r : ℕ+) (F : ShiftSpec.Phase),
    ∀ᵐ x ∂RandomRootsSpec.law (some (r, F)),
      LiftsEveryMarkedLimit r F (ShiftSpec.ofPrimeValues x)

/-- Any finite list of valid prime choices can be retained by a single realizing root. -/
def prescribedPrimeLiftStatement : Prop :=
  ∀ (r : ℕ+) (F : ShiftSpec.Phase) (S : Finset Nat.Primes) (v : S → Circle),
    (∀ p : S, v p ^ (r : ℕ) = F p.val.val) →
    ∃ f : ShiftSpec.Phase, (∀ p : S, f p.val.val = v p) ∧ LiftsEveryMarkedLimit r F f

def almostSureHaarStatement : Prop :=
  ∀ᵐ x ∂RandomRootsSpec.law none,
    Tendsto (ShiftSpec.markedEmpiricalLaw (ShiftSpec.ofPrimeValues x).circleExtend)
      atTop (𝓝 (PhaseModelSpec.phaseModelMarkedLaw .haar))

/-- The product of the sampling-mark law and the iid uniform law on the roots of unity. -/
def unityMarkedLaw (r : ℕ+) : ShiftSpec.MarkedLaw Circle :=
  ⟨ResidueSpec.residueHaar.prod
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (ShiftLimits.ProcessSpec.iid (⟨NoiseSpec.rootKernel r 1, inferInstance⟩ :
        ProbabilityMeasure Circle) : Measure (ShiftSpec.Path Circle))), inferInstance⟩

def almostSureUnityStatement : Prop :=
  ∀ r : ℕ+, ∀ᵐ x ∂RandomRootsSpec.law (some (r, (1 : ShiftSpec.Phase))),
    Tendsto (ShiftSpec.markedEmpiricalLaw (ShiftSpec.ofPrimeValues x).circleExtend)
      atTop (𝓝 (unityMarkedLaw r))

end
end ComplexShiftLimits.LiftRealizationSpec
