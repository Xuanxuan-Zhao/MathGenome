import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData
import Mathlib.Data.Fin.VecNotation

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.JointPowerSpec

open ProcessSpec PowerDataSpec LiftingSpec

noncomputable section

/-- The three rows, ordered as the original phase, the background, and the residual. -/
def powerRows {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N) (j : ℕ) :
    Fin 3 → Path Circle :=
  ![f.circleExtend, (powerBackground d j).circleExtend, (powerResidual d j).circleExtend]

abbrev powerRowsType := type_of% @powerRows

/-- Every joint limit satisfies the power relation simultaneously at all sites.
The lifted one-site laws converge along the same indices. -/
def jointPowerLimitStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N)
    (s : ℕ → ℕ) (μ : JointLaw (fun _ : Fin 3 => Circle)),
    IsShiftLimitAlong (fun j => jointPath (powerRows d (s j)))
      (selectedCutoffs (.positive d) ∘ s) μ →
    Stationary μ ∧
    (∀ a : Fin 3, IsShiftLimitAlong (fun j => powerRows d (s j) a)
      (selectedCutoffs (.positive d) ∘ s) (processMarginal a μ)) ∧
    (∀ᵐ x ∂(μ : Measure (JointPath (fun _ : Fin 3 => Circle))),
      ∀ h : ℤ, (x h 0) ^ (d.power : ℕ) = x h 1 * x h 2) ∧
    WeakConverges atTop (fun j => powerNoiseLaw (.positive d) (s j))
      (liftLaw d.power (marginal 0 (processMarginal 2 μ)))

/-- Extract from any subsequence of the selected cutoffs. A specified component or noise
limit along the input subsequence is retained on the further subsequence. -/
def jointPowerSubsequenceStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N)
    (s : ℕ → ℕ), StrictMono s →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (t : ℕ → ℕ) (μ : JointLaw (fun _ : Fin 3 => Circle)),
      StrictMono t ∧
      IsShiftLimitAlong (fun j => jointPath (powerRows d (s (t j))))
        (selectedCutoffs (.positive d) ∘ s ∘ t) μ ∧
      (∀ (a : Fin 3) (X : ProcessLaw Circle),
        IsShiftLimitAlong (fun j => powerRows d (s j) a)
          (selectedCutoffs (.positive d) ∘ s) X → processMarginal a μ = X) ∧
      (∀ ν : ProbabilityMeasure Circle,
        WeakConverges atTop (fun j => powerNoiseLaw (.positive d) (s j)) ν →
        liftLaw d.power (marginal 0 (processMarginal 2 μ)) = ν)

/-- With no admissible positive power only the original process is extracted,
and the constant noise laws converge to Haar. -/
def noPowerSubsequenceStatement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (hnone : ∀ r : ℕ+, ¬ AdmissiblePower f N r)
    (s : ℕ → ℕ), StrictMono s →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (t : ℕ → ℕ) (X : ProcessLaw Circle),
      StrictMono t ∧
      IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ s ∘ t) X ∧
      Stationary X ∧
      WeakConverges atTop
        (fun j => powerNoiseLaw (PowerData.noPower hnone) (s (t j))) circleHaar ∧
      (∀ X' : ProcessLaw Circle,
        IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ s) X' → X = X') ∧
      (∀ ν : ProbabilityMeasure Circle,
        WeakConverges atTop (fun j => powerNoiseLaw (PowerData.noPower hnone) (s j)) ν →
        circleHaar = ν)

end

end ShiftLimits.JointPowerSpec
