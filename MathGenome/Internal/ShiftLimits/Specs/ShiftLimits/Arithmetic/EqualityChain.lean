import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.JointPower

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ShiftLimits.EqualityChainSpec

open ArcSpec EntropySpec JointPowerSpec LiftingSpec PowerDataSpec ProcessSpec

noncomputable section

/-- The actual coupling of the divided process and the background root. -/
def residualRootJoining (P : ProcessLaw (Circle × Circle)) :
    ProcessLaw (Circle × Circle) :=
  P.map (symbolCoding fun p => (p.1 / p.2, p.2))

/-- Common conclusions for the actual coupling of `Z` and `Y`. -/
def ChainConclusion (α : ℝ) (X : ProcessLaw Circle)
    (P : ProcessLaw (Circle × Circle)) (ν : ProbabilityMeasure Circle)
    (lowerBounds : Prop) : Prop :=
  let Z := firstProcessMarginal P
  let Y := secondProcessMarginal P
  let μ := marginal 0 Z
  Stationary P ∧ processEntropy Y = 0 ∧
    arcEntropyRate α X = arcEntropyRate α Z ∧
    arcEntropyRate α Z ≤ arcEntropy α μ ∧ arcEntropy α μ ≤ arcEntropy α ν ∧
    (lowerBounds →
      arcEntropyRate α X = arcEntropy α ν ∧ μ = ν ∧ Z = iid ν ∧
        (P : Measure (Path (Circle × Circle))).map
          (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
          ((iid ν : ProcessLaw Circle) : Measure (Path Circle)).prod (Y : Measure (Path Circle)))

/-- The positive-power equality chain in any joint limit on a subsequence of the
selected cutoffs. The root is applied to the limiting background coordinate. -/
def positiveEqualityChainStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ {f : Phase} {N : ℕ → ℕ+}, Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∀ (d : PositivePowerData f N) (s : ℕ → ℕ), StrictMono s →
    ∀ (L : JointLaw (fun _ : Fin 3 => Circle)),
    IsShiftLimitAlong (fun j => jointPath (powerRows d (s j)))
      (selectedCutoffs (.positive d) ∘ s) L →
    let X := processMarginal 0 L
    let P := L.map (symbolCoding fun x => (x 0, rootSection d.power (x 1)))
    let Q := residualRootJoining P
    let μ := marginal 0 (firstProcessMarginal Q)
    let ν := liftLaw d.power (marginal 0 (processMarginal 2 L))
    (∀ᵐ x ∂(L : Measure (JointPath (fun _ : Fin 3 => Circle))), ∀ h : ℤ,
      (x h 0 / rootSection d.power (x h 1)) ^ (d.power : ℕ) = x h 2) ∧
    (ν : Measure Circle) = ((d.power : ℕ) : ℝ≥0∞)⁻¹ • ∑ j : Fin (d.power : ℕ),
      (rotateLaw (rootOfUnity d.power j) μ : Measure Circle) ∧
    ChainConclusion α X Q ν (∀ m, ArithmeticEntropyBound α (.positive d) m)

/-- With no admissible positive power the background is the constant identity,
and the limiting noise law is the Haar average of the rotated residual laws. -/
def noPowerEqualityChainStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α →
    ∀ {f : Phase} {N : ℕ → ℕ+} (hnone : ∀ r : ℕ+, ¬ AdmissiblePower f N r)
      (s : ℕ → ℕ), StrictMono s →
    ∀ X : ProcessLaw Circle,
    IsShiftLimitAlong (fun _ => f.circleExtend) (N ∘ s) X →
    let Q := X.map (symbolCoding fun x : Circle => (x, (1 : Circle)))
    let μ := marginal 0 X
    (∃ h : AEMeasurable (fun v => rotateLaw v μ) (circleHaar : Measure Circle),
      barycentre circleHaar (fun v => rotateLaw v μ) h = circleHaar) ∧
    firstProcessMarginal Q = X ∧
    ChainConclusion α X Q circleHaar (∀ m, ArithmeticEntropyBound α (.noPower hnone) m)

end

end ShiftLimits.EqualityChainSpec
