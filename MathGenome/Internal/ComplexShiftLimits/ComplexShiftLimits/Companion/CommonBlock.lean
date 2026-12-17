import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonBlock
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Unweight

open OrdinaryV89

namespace ComplexShiftLimits.Companion.CommonBlock

/-- The common-cutoff construction, including the exact profinite division at
every lifted position. The interval bound is built into the type of the position. -/
theorem changeOfScale : CommonBlockSpec.changeOfScaleStatement := by
  intro Ω mΩ M κ hκ hκ₁ B hB E hE length blocks hblocks
  filter_upwards [ShiftLimits.Coding.changeOfScale M κ hκ hκ₁ B hB E hE blocks hblocks]
    with l hl
  intro b
  obtain ⟨hcover, haux, hlaw, _, hbackground, hphases, hrows, hprediction⟩ := hl b
  exact ⟨hcover, haux, hlaw, fun x n =>
    CodingLift.coordinates M b x.1.1.val x.1.2.1 x.1.2.2.val n.val x.2,
    hbackground, hphases, hrows, hprediction⟩

end ComplexShiftLimits.Companion.CommonBlock
