import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtExtendShort
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtGoodZoom

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.RtRelativeSpec

open DiskSpec (UnitPhase disk)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (SphereCoefficient)
open RtOppDataSpec RtExtendShortSpec

/-- The two height tests in the original parameter, before the scale-`a` zoom. -/
def IsRelativeHeight (I : OppositeInitialData) (A : OppositeChoice)
    (upper : Bool) (u : ℂ) : Prop :=
  let r := Real.sqrt A.a
  let t := if upper then A.zPlus + (12 * r : ℝ) * Complex.I
    else A.zMinus - (12 * r : ℝ) * Complex.I
  u ∈ disk t (r / 2) ∧
    A.change u ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ I.exceptional ∧
    disk u (7 * r) ⊆ oppositeRectangle A 0

/-- Relative displacement control for any sequence of admissible balanced data.
The period mean and the earlier-time clearance are those of the same selected
earliest return. The height estimate holds for either choice of good center. -/
def relative_opposite_returns_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ)
    (ν : UnitPhase) (I : ℕ → OppositeInitialData) (A : ℕ → OppositeChoice)
    (s : ℕ → ℕ) (b₁ : ℕ → ℝ),
    OppositeInitialSequence hd f μ atTop ν I →
    (∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n)) →
    let a := fun n => (A n).a
    let r := fun n => Real.sqrt (a n)
    let U := fun n => oppositeChartDomain (I n) (A n)
    let P := fun n => oppositeChart (I n) (A n)
    let R := fun n => oppositeRectangle (A n)
    (∀ᶠ n in atTop, 0 < s n ∧ a n ≤ b₁ n ∧ b₁ n ≤ 2 * a n ∧
      ChartPowerNearTranslation f (s n) (U n) (P n) (R n (-((A n).b + r n)))
        (-((A n).sign * b₁ n : ℝ) : ℂ) (2 * (a n) ^ 6)) →
    ∃ (q p : ℕ → ℕ) (m : ℕ → ℂ) (C K c : ℝ), 0 < C ∧ 0 < K ∧ 0 < c ∧
      (∀ᶠ n in atTop,
        IsEarliestSmallReturn f (U n) (P n) (a n) (q n) (p n) ∧
        PropagatedReturn f (U n) (P n) (R n (4 * r n)) (a n) C (p n) (m n) ∧
        ‖m n‖ ≤ 2 * oppositeReturnGamma * a n ∧
        (∀ l, 0 < l → l < p n →
          ∀ z : chartReturnDomain f l (U n) (P n), z.val ∈ R n (4 * r n) →
            oppositeReturnGamma * a n / 2 < ‖chartReturnDisplacement f l (U n) (P n) z‖)) ∧
      let D := fun n z => LimitSpec.chartInverse (U n) (P n)
        (ratIterate f (p n) (P n z)) - z
      (∀ upper : Bool, ∃ u : ℕ → ℂ, ∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n)) ∧
      (∀ (upper : Bool) (u : ℕ → ℂ),
        (∀ᶠ n in atTop, IsRelativeHeight (I n) (A n) upper (u n)) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
          ‖D n (u n + ((t * a n : ℝ) : ℂ)) / m n - 1‖ < ε) ∧
      (∀ᶠ n in atTop, m n ≠ 0 ∧ ∀ z ∈ R n (10 * r n),
        ‖D n z - m n‖ ≤ K * ‖m n‖ * Real.exp (-c / r n))

end YeChenII.RtRelativeSpec
