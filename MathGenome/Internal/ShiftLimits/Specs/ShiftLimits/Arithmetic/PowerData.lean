import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Lifting
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.Arc
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.PowerDataSpec

noncomputable section

/-- The height and prime distance bounds for a primitive twist at one cutoff. -/
def TwistBounds (v : Phase) (N : ℕ+) (χ : LocalUniformity.ModelCharacter)
    (t C : ℝ) : Prop :=
  |t| ≤ (N : ℝ) ^ C ∧ Phase.delta (N : ℕ) v (Phase.characterStar χ * Phase.twist t) ≤ C

/-- A realization of the positive exponent on a subsequence of the original cutoffs. -/
structure PowerApproximation (f : Phase) (N : ℕ → ℕ+) (r : ℕ+) where
  subsequence : ℕ → ℕ
  strictMono_subsequence : StrictMono subsequence
  character : LocalUniformity.ModelCharacter
  bound : ℝ
  bound_pos : 0 < bound
  frequency : ℕ → ℝ
  bounds : ∀ j, TwistBounds (f ^ (r : ℕ)) (N (subsequence j)) character (frequency j) bound

/-- Admissibility is tested on all infinite subsequences of the original sequence. -/
def AdmissiblePower (f : Phase) (N : ℕ → ℕ+) (r : ℕ+) : Prop :=
  Nonempty (PowerApproximation f N r)

/-- The final subsequence realizes the least admissible power and has a simultaneous
prime limit. The phase `persistent` is the completely multiplicative extension of that limit. -/
structure PositivePowerData (f : Phase) (N : ℕ → ℕ+) where
  power : ℕ+
  approximation : PowerApproximation f N power
  minimal : ∀ r : ℕ+, AdmissiblePower f N r → power ≤ r
  persistent : Phase
  primeLimit : ∀ p : ℕ, p.Prime →
    Tendsto (fun j =>
      ((f ^ (power : ℕ)) *
        (Phase.characterStar approximation.character * Phase.twist (approximation.frequency j)).conj) p)
      atTop (𝓝 (persistent p))

/-- Either no positive power is admissible or a least power is realized with prime limits. -/
inductive PowerData (f : Phase) (N : ℕ → ℕ+)
  | noPower (none_admissible : ∀ r : ℕ+, ¬ AdmissiblePower f N r)
  | positive (data : PositivePowerData f N)

/-- The exponent set to zero in the absence of an admissible power. -/
def selectedPower {f : Phase} {N : ℕ → ℕ+} : PowerData f N → ℕ
  | .noPower _ => 0
  | .positive d => (d.power : ℕ)

/-- The original cutoffs in the no-power case and the selected cutoffs otherwise. -/
def selectedCutoffs {f : Phase} {N : ℕ → ℕ+} : PowerData f N → ℕ → ℕ+
  | .noPower _ => N
  | .positive d => N ∘ d.approximation.subsequence

/-- The background `A_j = χ* w · n^(it_j)`. -/
def powerBackground {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N) (j : ℕ) : Phase :=
  Phase.characterStar d.approximation.character * d.persistent *
    Phase.twist (d.approximation.frequency j)

/-- The residual `g_j = f^r · conj(A_j)`. -/
def powerResidual {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N) (j : ℕ) : Phase :=
  f ^ (d.power : ℕ) * (powerBackground d j).conj

/-- The law of the phase at a uniform positive input up to the cutoff. -/
def phasePrefixLaw (v : Phase) (N : ℕ+) : ProbabilityMeasure Circle :=
  (ProcessSpec.uniformPrefix N).map (fun n : ℕ => v n)

/-- The one-site noise law computed from the residual, or Haar in the no-power case. -/
def powerNoiseLaw {f : Phase} {N : ℕ → ℕ+} : PowerData f N → ℕ → ProbabilityMeasure Circle
  | .noPower _ => fun _ => ProcessSpec.circleHaar
  | .positive d => fun j =>
    LiftingSpec.liftLaw d.power
      (phasePrefixLaw (powerResidual d j) (N (d.approximation.subsequence j)))

/-- The bound at a fixed positive word length, using the extended-real limit inferior. -/
def ArithmeticEntropyBound (α : ℝ) {f : Phase} {N : ℕ → ℕ+}
    (data : PowerData f N) (m : ℕ+) : Prop :=
  0 ≤ Filter.liminf (fun j =>
    ((ArcSpec.arcWordEntropy α
        (ProcessSpec.empiricalWordLaw f.circleExtend (selectedCutoffs data j) (m : ℕ)) /
      (m : ℝ) - ArcSpec.arcEntropy α (powerNoiseLaw data j) : ℝ) : EReal)) atTop

/-- The universal criterion `B_ar` for a fixed admissible arc width. -/
def ArithmeticEntropyCriterion (α : ℝ) : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (data : PowerData f N) (m : ℕ+), ArithmeticEntropyBound α data m

/-- Theorem 4.1(i), with a bound uniform over all cutoffs of the sequence
producing the shift limit, and with a primitive character allowed to vary at each cutoff. -/
def MomentInverseCondition : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+) (X : ProcessSpec.ProcessLaw Circle),
    ProcessSpec.IsShiftLimitAlong (fun _ => f.circleExtend) N X →
    ∀ (H : Finset ℤ) (a : ℤ → ℤ), (∀ h ∈ H, a h ≠ 0) →
      MomentsSpec.processMoment X H a ≠ 0 →
      ∀ h ∈ H, ∃ C : ℝ, 0 < C ∧ ∀ j,
        ∃ (χ : LocalUniformity.ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ C ∧ TwistBounds (f ^ a h) (N j) χ t C

/-- Theorem 4.1(ii), expressed as equality of the limit law with the iid
process having its own marginal at zero. -/
def RowIndependenceCondition : Prop :=
  ∀ (g : ℕ → Phase) (N : ℕ → ℕ+) (X : ProcessSpec.ProcessLaw Circle),
    Phase.PrimeConvergence g → Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) g →
    ProcessSpec.IsShiftLimitAlong (fun j => (g j).circleExtend) N X →
    X = ProcessSpec.iid (ProcessSpec.marginal 0 X)

abbrev PowerApproximationValue := @PowerApproximation
abbrev PositivePowerDataValue := @PositivePowerData
abbrev PowerDataValue := @PowerData

abbrev TwistBoundsType := type_of% @TwistBounds
abbrev PowerApproximationType := type_of% @PowerApproximation
abbrev AdmissiblePowerType := type_of% @AdmissiblePower
abbrev PositivePowerDataType := type_of% @PositivePowerData
abbrev PowerDataType := type_of% @PowerData
abbrev selectedPowerType := type_of% @selectedPower
abbrev selectedCutoffsType := type_of% @selectedCutoffs
abbrev powerBackgroundType := type_of% @powerBackground
abbrev powerResidualType := type_of% @powerResidual
abbrev phasePrefixLawType := type_of% @phasePrefixLaw
abbrev powerNoiseLawType := type_of% @powerNoiseLaw
abbrev ArithmeticEntropyBoundType := type_of% @ArithmeticEntropyBound
abbrev ArithmeticEntropyCriterionType := type_of% @ArithmeticEntropyCriterion
abbrev MomentInverseConditionType := type_of% @MomentInverseCondition
abbrev RowIndependenceConditionType := type_of% @RowIndependenceCondition

end

end ShiftLimits.PowerDataSpec
