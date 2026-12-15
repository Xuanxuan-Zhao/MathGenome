import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChord

set_option autoImplicit false

namespace Specs.Geo05.KChordTriangle

/-- The triangle inequality for the chosen cone rays at radii (1,r,1)
implies the triangle inequality for their angles. -/
def angleTriangleType : Prop :=
  ∀ A B T : ℝ, A ∈ Set.Icc 0 Real.pi → B ∈ Set.Icc 0 Real.pi →
    T ∈ Set.Icc 0 Real.pi →
    (∀ r : ℝ, 0 ≤ r →
      KChord.chordValue 1 1 T ≤ KChord.chordValue 1 r A + KChord.chordValue r 1 B) →
    T ≤ A + B

end Specs.Geo05.KChordTriangle
