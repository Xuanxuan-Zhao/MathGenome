import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.ThreePoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThreePoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

open OrdinaryV89

namespace ShiftLimits.Coding

theorem mixedThreePoint : ThreePointSpec.mixedThreePointStatement := by
  intro h l hh hl f g hf hg hmf hmg hC
  have hf' := (multiplicative_dichotomy f).mpr hmf
  have hg' := (multiplicative_dichotomy g).mpr hmg
  simpa only [prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast,
    LocalUniformity.initialSegment] using
    AffineThreePoint.mixedThreePoint h l hh hl f g hf hg hf' hg' hC

theorem threePoint : ThreePointSpec.threePointStatement := by
  intro h l hh hl hC
  simpa only [prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast,
    LocalUniformity.initialSegment] using
    AffineThreePoint.threePoint h l hh hl hC

end ShiftLimits.Coding
