import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace A056
variable {X Y : Type*}

namespace FiberData

-- Expose the same objects used in downstream statements.
abbrev fiber := A056.fiber (X := X) (Y := Y)
abbrev weightedMultiplicity := A056.weightedMultiplicity (X := X) (Y := Y)
abbrev signedMultiplicity := A056.signedMultiplicity (X := X) (Y := Y)

variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
abbrev sliceLIntegral := A056.sliceLIntegral (X := X) (Y := Y)
abbrev sliceIntegral := A056.sliceIntegral (X := X) (Y := Y)

end FiberData

theorem weightedMultiplicity_eq_tsum (U : Set X) (f : X → Y) (g : X → ℝ≥0∞) (y : Y) :
    weightedMultiplicity U f g y = ∑' x : fiber U f y, g x :=
  (ENNReal.tsum_eq_iSup_sum (f := fun x : fiber U f y => g x)).symm

end A056
