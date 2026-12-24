import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Fill

open Set

namespace YeChenII.EnFillSpec

open DiskSpec (S sphericalDiam)
open RatdefsSpec (Rat ratIterate)
open FillSpec (fill)

/-- A threshold for a fixed rational map works both for a single step and for
every time in any finite segment of small forward images. -/
def en_fill_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d,
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ Real.pi / 10 ∧
      (∀ E : Set S, IsCompact E → IsConnected E → sphericalDiam E < ν →
        sphericalDiam (f.val '' E) < Real.pi / 10 ∧
          f.val '' fill E ⊆ fill (f.val '' E)) ∧
      (∀ (E : Set S) (n : ℕ), IsCompact E → IsConnected E →
        (∀ j ≤ n, sphericalDiam (ratIterate f j '' E) < ν) →
        ∀ j ≤ n, ratIterate f j '' fill E ⊆ fill (ratIterate f j '' E))

end YeChenII.EnFillSpec
