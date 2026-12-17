import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Zoom
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Mertens

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.PowerCutsSpec

open ShiftSpec ApproximationSpec DecisionDataSpec ReadPhaseSpec RadialSpec
open NoiseSpec (PartSize)
open NoiseDataSpec PhaseModelSpec PolynomialSpec ZoomSpec

noncomputable section

/-- The logarithmic scale of the shorter prefixes. Divergence is required
only at the original cutoffs. -/
def IsPowerCut (N M : ℕ → Positive) (a : PartSize) : Prop :=
  Tendsto (fun j => (N j : ℕ)) atTop atTop ∧
  (∀ j, M j ≤ N j) ∧
  Tendsto (fun j => Real.log (M j : ℕ) / Real.log (N j : ℕ)) atTop (𝓝 (a : ℝ))

def primeTailStatement : Prop :=
  ∀ (N M : ℕ → Positive) (a : PartSize), IsPowerCut N M a →
    Tendsto (fun j => 4 * ∑ p ∈
      LocalUniformity.primesUpTo (N j : ℕ) \ LocalUniformity.primesUpTo (M j : ℕ),
      1 / (p : ℝ)) atTop (𝓝 (4 * Real.log (1 / (a : ℝ))))

/-- Membership in the shorter-prefix approximation subgroup, tested with
either sign and on any further subsequence, agrees with the original decision. -/
def approximationSubgroupStatement : Prop :=
  ∀ (f : Phase) (N M : ℕ → Positive) (a : PartSize),
    IsSimultaneousPowerDecision f N → IsPowerCut N M a →
    ∀ (s : ℕ → ℕ), StrictMono s →
    ∀ k : ℤ, HasFixedCharacterApproximation (f ^ k) (M ∘ s) ↔ k ∈ signedDecidedPowers f N

def radialCentreStatement : Prop :=
  ∀ (N M : ℕ → Positive) (a : PartSize), IsPowerCut N M a →
    ∀ (B : Set Nat.Primes) (r : RadialLogWeights B), AdmissibleRadial B r →
    Tendsto (fun j => radialCentre B r (M j) - radialCentre B r (N j)) atTop (𝓝 0)

def haarLimitStatement : Prop :=
  ∀ (f : Phase) (N M : ℕ → Positive) (a : PartSize),
    IsSimultaneousPowerDecision f N → IsPowerCut N M a →
    decidedPowers f N = ∅ →
    Tendsto (fun j => residuePhaseEmpirical f (M j)) atTop
      (𝓝 (residuePhaseMarginal (phaseModelMarkedLaw .haar)))

/-- The unchanged least positive index is used before normalizing a possible
noise stabilizer. The marked law uses independent noise and the same residue
as the empirical phase word. -/
def movingLimitStatement : Prop :=
  ∀ (f : Phase) (N M : ℕ → Positive) (a : PartSize),
    exactPowers f = {0} → IsSimultaneousPowerDecision f N → IsPowerCut N M a →
    ∀ (hne : (decidedPowers f N).Nonempty)
      (χ : ResidueSpec.ModelCharacter) (freq : ℕ → ℝ) (w : Phase)
      (d : Positive) (β : ℝ) (centre : Circle) (m : ResidualMarkData),
    let b := firstDecidedPower f N hne
    IsPoweredDecisionData (f ^ (b : ℕ)) N (.moving χ freq w d β centre m) →
    ∀ (l : Positive) (v : ℝ), HasPolynomialScale l v M freq →
    ∃ (J ρ : ProbabilityMeasure Circle), IsJumpLaw m.jump J ∧ IsZoomNoise m.intensity a J ρ ∧
      Tendsto (fun j => residuePhaseEmpirical f (M j)) atTop
        (𝓝 (residuePhaseMarginal
          (liftMarkedPhase b (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw l v) ρ))))

end
end ComplexShiftLimits.PowerCutsSpec
