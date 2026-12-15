import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann

/-! Busemann functions and lines with prescribed increase for C04.10. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- The supremum of `t - dist x (γ(t))` over nonnegative times. -/
noncomputable abbrev busemannPlus (γ : GeodesicLine X) (x : X) : ℝ :=
  BusemannSpec.busemannPlus γ x

/-- The supremum of `t - dist x (γ(-t))` over nonnegative times. -/
noncomputable abbrev busemannMinus (γ : GeodesicLine X) (x : X) : ℝ :=
  BusemannSpec.busemannMinus γ x

/-- The line `α` passes through `x` at time zero and satisfies
`b (α(t)) = b x + t` for every real time. -/
abbrev PrescribedBusemannIncrease (b : X → ℝ) (x : X) (α : GeodesicLine X) : Prop :=
  BusemannSpec.PrescribedBusemannIncrease b x α

end Geo05
