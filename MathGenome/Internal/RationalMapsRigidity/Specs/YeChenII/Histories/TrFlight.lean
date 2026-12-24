import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular

open Filter Set
open scoped Topology

namespace YeChenII.TrFlightSpec

open AngularSpec CoefficientSpec CoverdefsSpec DiskSpec HiFlightDataSpec
open HiLevelSequenceSpec HiTargetDefsSpec HistorySpec LimitSpec RatdefsSpec TrDefWitnessSpec

/-- Proposition 15.2. The length in the witness conclusion is the full
length, including the incoming witness when present. -/
def criticalFlightTransfer_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightData f u),
    ScalesComparable (freeFilter u) a.toCriticalFlightSegment.suffixWidth a.r ∧
    AngularSingularity (freeFilter u) (fun _ => univ)
      (fun n => planeSphereBeltramiPull (A a.qCoord a.qPhase a.q.val (a.r n)) a.μ) a.varpi ∧
    a.varpi ≠ 0 ∧
    (∀ b : FlightWitnessPrefix, a.witnessPrefix = some b →
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
        StrongWitness f a.xStar a.q.val (a.r n) (flightUnitsOnSphere (a.units n))
          B (a.totalLength n) I)

/-- With zero cutoffs the only late radius test is at level zero,
and the early exclusion is vacuous for every target chart. -/
def criticalFlightZeroCutoffs_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (levels : LevelHistorySequence f u)
    (s : ℕ → HistoryUnits f) (chart : ℕ → ℂ → S) (α₀ : ℝ),
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u, ∀ c : HistoryCriticalPoint f,
      coveringRadius ((levels.history n).level 0) c.val ≤ (s n c).val ∧ (s n c).val ≤ C) →
    HasTransferCutoffs levels (fun _ _ => 0) s ∧
    HasEarlyCriticalDiskExclusion (f := f) u (fun _ _ => 0) chart α₀

/-- At a label of zero ordinary radius the minimum displayed in
Proposition 15.2 is positive, bounded by one, and is an admissible
unit for all the intermediate distance tests at that label. -/
def criticalFlightZeroRadiusUnit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (a : CriticalFlightSegment f u),
    ∀ᶠ n in freeFilter u, ∀ c : HistoryCriticalPoint f,
      coveringRadius (a.levels.history n |>.level 0) c.val = 0 →
      let distances := {v : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i < a.length n ∧
        v = sphericalDist (ratIterate f i a.p.val) c.val}
      ∃ s : ℝ, IsLeast (insert 1 distances) s ∧ 0 < s ∧ s ≤ 1 ∧
        coveringRadius (a.levels.history n |>.level 0) c.val ≤ s ∧
        ∀ i : ℕ, 1 ≤ i → i < a.length n →
          s ≤ sphericalDist (ratIterate f i a.p.val) c.val

end YeChenII.TrFlightSpec
