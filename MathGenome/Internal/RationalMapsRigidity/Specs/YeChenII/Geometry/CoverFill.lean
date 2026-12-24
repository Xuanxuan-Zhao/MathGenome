import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnFill
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs

open Set

namespace YeChenII.CoverFillSpec

open DiskSpec (S disk unitDisk sphericalDiam)
open RatdefsSpec (Rat ratIterate)
open CoverdefsSpec (IsPlaneSphereHolomorphicCover)
open FillSpec (fill)

/-- The same small-image threshold applies to every finite pullback segment
of a fixed rational map. The terminal Jordan disk may be the entire target. -/
def cover_fill_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d,
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ Real.pi / 10 ∧
      ∀ {k : ℕ} {V U : Set S} {x : S} {p : ℂ → S} {r : ℝ},
        IsOpen V → x ∈ (ratIterate f k) ⁻¹' V →
        let W := connectedComponentIn ((ratIterate f k) ⁻¹' V) x
        IsPlaneSphereHolomorphicCover unitDisk W p →
        0 ≤ r → r < 1 →
        let E := p '' Metric.closedBall 0 r
        (∀ j ≤ k, sphericalDiam (ratIterate f j '' E) < ν) →
        IsOpen U → Nonempty (U ≃ₜ ↥unitDisk) → U ⊆ V →
        Real.pi / 3 ≤ sphericalDiam Uᶜ → ratIterate f k '' E ⊆ U →
        fill E ⊆ W ∧ InjOn p (disk 0 r)

end YeChenII.CoverFillSpec
