import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData

open Filter Set

noncomputable section

namespace YeChenII.RtImprovementSpec

open CoefficientSpec (SphereCoefficient)
open DiskSpec (UnitPhase)
open RatdefsSpec (Rat)
open RtOppDataSpec

/-- An arbitrary sequence of admissible choices admits eventually a new
admissible choice with a strictly smaller marked displacement. -/
def improveOppositeChoice_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ}
    {ν : UnitPhase} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice},
    OppositeInitialSequence hd f μ atTop ν I →
    (∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n)) →
    ∀ᶠ n in atTop, ∃ B : OppositeChoice,
      IsOppositeChoice f (I n) B ∧
      B.a ≤ 2 * oppositeReturnGamma * (A n).a ∧
      Real.sqrt B.a < Real.sqrt (A n).a / 1000 ∧
      (A n).a ≤ B.b ∧ B.b ≤ 2 * (A n).a ∧
      oppositeRectangle B (-(8 * B.b + 5 * Real.sqrt B.a)) ⊆
        oppositeRectangle (A n) (15 * Real.sqrt (A n).a) ∧
      ∃ h : (I n).cStar ∈ chartReturnDomain f B.exactTime (I n).domain (I n).chart,
        markedDisplacement f (I n) B.exactTime h ≤ 2 * B.a ∧
        2 * B.a < (A n).a / 2

end YeChenII.RtImprovementSpec
