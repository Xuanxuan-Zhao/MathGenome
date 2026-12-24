import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRecorddefs

noncomputable section

namespace YeChenII.RecordsSpec

open Set
open ClBallSpec ClHyperSpec ClRecorddefsSpec

/-- The first return at every periodic point of a generic map has nonzero derivative. -/
def periodicMultiplier_ne_zero_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (b : B.ball), Generic (B.rat b) →
    ∀ (x : DiskSpec.S) (p : ℕ), DynSpec.HasExactPeriod (B.rat b) x p →
      CyclesSpec.returnMultiplier (B.rat b) x p ≠ 0

/-- At a generic parameter the marked attracting cycles are nonsuperattracting. -/
def basinMultiplier_ne_zero_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (b : B.ball), Generic (B.rat b) →
    ∀ j, basinMultiplier B b j ≠ 0

/-- The first-entry construction at the given generic parameter. The index type
contains the multipliers and precisely the records that are left unfixed. -/
def basinRecords_exist_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d) (b₀ : B.ball), Generic (B.rat b₀) →
    ∃ R : BasinRecords B,
      R.center = b₀.val ∧ R.normalizationBase.val = b₀.val ∧
      (∀ j : BasinPhase B, ∀ i : Fin (2 * d - 2), ∀ m : ℕ,
        ClRecorddefsSpec.BasinCoordinates.criticalOrbit
            R.toBasinCoordinates R.normalizationBase i m ∉
          (R.phaseChart j).closedDisk b₀.val (R.phaseRadius j.1) \
            (R.phaseChart j).disk b₀.val (R.phaseRadius j.1)) ∧
      (∀ b : R.toBasinCoordinates.domain,
        MapsTo (R.toBasinCoordinates.rat b).val (R.toBasinCoordinates.trappingSet b)
          (R.toBasinCoordinates.trappingSet b)) ∧
      DifferentiableOn ℂ R.data R.toBasinCoordinates.domain ∧
      Nat.card R.DataIndex = B.attracted.card ∧
      (B.cycleCount = 0 → IsEmpty R.DataIndex ∧
        ∀ b, R.toBasinCoordinates.trappingSet b = ∅)

end YeChenII.RecordsSpec
