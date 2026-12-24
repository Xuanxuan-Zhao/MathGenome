import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness

open Filter Set
open scoped Topology

namespace YeChenII.TrPositiveSpec
open Classical

open DegreeDefsSpec (criticalSet localDegree)
open DiskSpec (S disk sphericalDist)
open HiRescaledSpec (RescaledHistory IsPositiveRescaledHistory)
open HistorySpec (HistoryCriticalPoint)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)
open RatdefsSpec (Rat)
open TrDefWitnessSpec (StrongWitness)

/-- Proposition 14.6, with the inverse branches at the actual history lengths.
The witness conclusion applies at any reference point satisfying the stated
source-distance estimate, in particular the designated Lebesgue point. -/
def rescaledPositiveScale_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    IsPositiveRescaledHistory h →
    (∀ α : ℝ, ‖h.F 0‖ < α → α < h.α₀ →
      h.F '' h.positiveComponent α = disk 0 α) ∧
    (∀ z ∈ h.kernel, h.F z = 0 → deriv h.F z ≠ 0) ∧
    localDegree f.val h.q = 2 ∧
    ∀ xStar : S,
      ScaleIsBigO (freeFilter u)
        (fun n => sphericalDist (h.levels.history n).source xStar) h.sourceScale →
      Tendsto h.r (freeFilter u) (𝓝 0) ∧
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
        StrongWitness f xStar h.q (h.r n)
          (fun c => if hc : c ∈ criticalSet univ f.val then
            (h.units n (⟨c, hc⟩ : HistoryCriticalPoint f)).val else 0)
          B (h.levels.history n).length I

end YeChenII.TrPositiveSpec
