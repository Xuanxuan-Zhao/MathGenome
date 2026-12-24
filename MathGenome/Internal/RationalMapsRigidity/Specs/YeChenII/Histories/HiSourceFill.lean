import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPolygon
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFill

open Filter Set

namespace YeChenII.HiSourceFillSpec

open DiskSpec (disk)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat)
open HiRescaledSpec

/-- The source filling implication, stated for bounded open regions with connected
closure and connected frontier, so it includes the bounded side of any plane Jordan curve.
The target disk may be chosen independently of the disk defining the positive component. -/
def rescaledSourceFill_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ Ω : Set ℂ, IsOpen Ω → IsCompact (closure Ω) →
    IsConnected (closure Ω) → IsConnected (frontier Ω) → frontier Ω ⊆ h.kernel →
    ∀ w : ℂ, ∀ R : ℝ, 0 < R →
    (∀ᶠ n in freeFilter u, h.terminalChart n '' disk w R ⊆ (h.levels.history n).level 0) →
    (∃ K : Set ℂ, IsCompact K ∧ K ⊆ disk w R ∧ ∀ᶠ n in freeFilter u,
      MapsTo (h.prefix 0 n) (frontier Ω) K) →
    Ω ⊆ h.kernel

def positiveSourceSimplyConnected_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    IsPositiveRescaledHistory h → ∀ α : ℝ, ‖h.F 0‖ < α → α < h.α₀ →
    IsSimplyConnected (h.positiveComponent α)

def smallerSourceSimplyConnected_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u),
    IsSmallerRescaledHistory h → IsSimplyConnected h.kernel

end YeChenII.HiSourceFillSpec
