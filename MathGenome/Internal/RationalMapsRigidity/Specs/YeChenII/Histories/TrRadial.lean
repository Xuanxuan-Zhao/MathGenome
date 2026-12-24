import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialData

open MeasureTheory

namespace YeChenII.TrRadialSpec

open HiRadialDataSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- The boundary test (Lemma 14.10). In the positive-scale case the disk
and shift in the bad-direction predicate may depend on the angle. A fixed
shift is included by taking a constant sequence in `HasRadialShift`. -/
def radialBoundaryTest_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → α < h.α₀) →
    HasRescaledRelationGap h data.domain →
    ∀ᵐ θ : ℝ ∂volume, ¬ IsBadRadialDirection data α θ

end YeChenII.TrRadialSpec
