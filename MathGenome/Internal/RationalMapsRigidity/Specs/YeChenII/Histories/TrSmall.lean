import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

namespace YeChenII.TrSmallSpec

/-- Proposition 14.7. The smaller terminal scale is incompatible with the
common rescaled history hypotheses and the early critical point test. -/
def smallerTerminalScale_type : Prop :=
  ∀ {d : ℕ} {f : RatdefsSpec.Rat d} {u : LimitSpec.FreeUltrafilter}
    {h : HiRescaledSpec.RescaledHistory f u}, HiRescaledSpec.IsSmallerRescaledHistory h → False

end YeChenII.TrSmallSpec
