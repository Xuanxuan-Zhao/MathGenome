import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFiniteTimes

open Filter
open scoped Topology

namespace YeChenII.RtMinimumSpec

open DiskSpec (UnitPhase)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open DynSpec (juliaSet)
open RtOppDataSpec

/-- The original two times and the identity change give an admissible choice.
The fixed smallness threshold is available eventually since the steps tend to zero. -/
def identityOppositeChoice_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
    (I : OppositeInitialData), IsOppositeInitialData f μ ν I → I.b₀ ≤ 1 / 100 →
    IsOppositeChoice f I
      { a := I.a₀, b := I.b₀, sign := I.sign, changeDomain := Set.univ, change := id,
        zMinus := I.cMinus, zPlus := I.cPlus,
        exactTime := I.exactTime, oppositeTime := I.oppositeTime }

/-- The enlarged rectangle stays in the initial chart after the change.
The image of the rectangle contains the disk of radius one quarter with a uniform
margin, witnessed by the larger closed disk covered using the half disk. -/
def oppositeChoiceMargins_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
    (I : OppositeInitialData), IsOppositeInitialData f μ ν I → I.b₀ ≤ 1 / 100 →
    ∀ A : OppositeChoice, IsOppositeChoice f I A →
      oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a)) ⊆ oppositeChartDomain I A ∧
      Metric.closedBall 0 (1 / 2) ⊆ oppositeRectangle A 0 ∧
      Metric.closedBall 0 (1 / 3) ⊆ A.change '' Metric.closedBall 0 (1 / 2)

/-- Every admissible exact step returns the mark to the original chart and its
displacement there is comparable to the exact step length. -/
def markedDisplacementBounds_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
    (I : OppositeInitialData), IsOppositeInitialData f μ ν I → I.b₀ ≤ 1 / 100 →
    ∀ A : OppositeChoice, IsOppositeChoice f I A →
      ∃ h : I.cStar ∈ chartReturnDomain f A.exactTime I.domain I.chart,
        A.a / 2 ≤ markedDisplacement f I A.exactTime h ∧
        markedDisplacement f I A.exactTime h ≤ 2 * A.a

/-- At a fixed sufficiently small index, the eligible exact times are finite
and the displacement at the Julia mark has a minimizing choice. -/
def existsMarkedDisplacementMinimum_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
    (I : OppositeInitialData), IsOppositeInitialData f μ ν I → I.b₀ ≤ 1 / 100 →
    I.chart I.cStar ∈ juliaSet f →
    Set.Finite {j : ℕ | ∃ A : OppositeChoice, IsOppositeChoice f I A ∧ A.exactTime = j} ∧
    ∃ A : OppositeChoice, IsMarkedDisplacementMinimum f I A

/-- Along the initial sequence the good Julia mark admits a minimizing choice
eventually, with the bounds on its displacement. -/
def eventuallyMarkedDisplacementMinimum_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (μ : SphereCoefficient Set.univ)
    (l : Filter ℕ) (ν : UnitPhase) (data : ℕ → OppositeInitialData),
    OppositeInitialSequence hd f μ l ν data →
    ∀ᶠ n in l, ∃ A : OppositeChoice, IsMarkedDisplacementMinimum f (data n) A ∧
      ∃ h : (data n).cStar ∈ chartReturnDomain f A.exactTime (data n).domain (data n).chart,
        A.a / 2 ≤ markedDisplacement f (data n) A.exactTime h ∧
        markedDisplacement f (data n) A.exactTime h ≤ 2 * A.a

end YeChenII.RtMinimumSpec
