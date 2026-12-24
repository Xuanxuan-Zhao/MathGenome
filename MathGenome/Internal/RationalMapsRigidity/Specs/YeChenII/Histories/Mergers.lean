import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

namespace YeChenII.MergersSpec

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- In the positive-scale setting the component through the origin covers
the entire target disk, as in Proposition (tr:positive). -/
def positiveComponentSurjective_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ), IsPositiveRescaledHistory h → ‖h.F 0‖ < α → α < h.α₀ →
      h.F '' h.positiveComponent α = disk 0 α

end YeChenII.MergersSpec
