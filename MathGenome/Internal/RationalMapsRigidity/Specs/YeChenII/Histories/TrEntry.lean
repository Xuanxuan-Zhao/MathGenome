import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mark
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate)

namespace YeChenII.TrEntrySpec
open Classical

open CoefficientSpec (SphereCoefficient)
open DiskSpec (S UnitPhase A disk sphericalDist)
open FieldsSpec (NormalizedJuliaField)
open HiLevelSequenceSpec (LevelHistorySequence HasTransferCutoffs)
open HiTargetDefsSpec (HasTransferTarget HasEarlyCriticalDiskExclusion)
open HistorySpec (HistoryCutoffs HistoryUnits HistoryCriticalPoint)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO ScalesComparable)
open TrDefWitnessSpec (StrongWitness)

/-- Corollary 15.1. The landing is interior in the limiting reference chart,
and the earlier marks are uniformly separated in the prescribed physical units. -/
def historyEntryWitness_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) {f : RatdefsSpec.Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (μ : SphereCoefficient univ)
    (sourceCoord targetCoord : SphereCoordinate) (targetPhase : UnitPhase)
    (xStar q : S) (a : ℂ) (r : ℕ → ℝ) (α₀ : ℝ)
    (m : ℕ → HistoryCutoffs f) (s : ℕ → HistoryUnits f)
    (z : ℕ → ℂ) (ζ : ℂ),
    NormalizedJuliaField hd f μ →
    MarkSpec.coefficientLebesgueValue sourceCoord μ xStar a → ‖a‖ = 1 →
    HasTransferCutoffs data m s →
    HasTransferTarget data targetCoord targetPhase q r α₀ →
    HasEarlyCriticalDiskExclusion u m (fun n => A targetCoord targetPhase q (r n)) α₀ →
    (∀ᶠ n in freeFilter u, A targetCoord targetPhase q (r n) (z n) = (data.history n).mark 0) →
    Tendsto z (freeFilter u) (𝓝 ζ) → ζ ∈ disk 0 α₀ →
    ScaleIsBigO (freeFilter u) (fun n => sphericalDist (data.history n).source xStar)
      (fun n => (data.history n).radius (Fin.last (data.history n).length)) →
    ∀ γ : ℝ, 0 < γ →
      (∀ᶠ n in freeFilter u, ∀ i : Fin ((data.history n).length + 1), 1 ≤ i.val →
        ∀ c : HistoryCriticalPoint f, γ * (s n c).val ≤ sphericalDist ((data.history n).mark i) c.val) →
      ScalesComparable (freeFilter u)
        (fun n => (data.history n).width (Fin.last (data.history n).length)) r ∧
      Tendsto r (freeFilter u) (𝓝 0) ∧
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
        StrongWitness f xStar q (r n)
          (fun c => if hc : c ∈ DegreeDefsSpec.criticalSet univ f.val then
            (s n (⟨c, hc⟩ : HistoryCriticalPoint f)).val else 0)
          B (data.history n).length I

end YeChenII.TrEntrySpec
