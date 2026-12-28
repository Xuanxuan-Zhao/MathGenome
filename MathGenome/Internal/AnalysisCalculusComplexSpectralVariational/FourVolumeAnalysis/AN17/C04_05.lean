import MathGenome.Internal.VariationalMethods.VariationalNotes.FixedPoints.Brouwer

namespace FourVolumeAnalysis.AN17

universe u

/-- AN17-C04-05, Brouwer's fixed-point theorem on a compact convex set. -/
theorem brouwerFixedPoint (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : Set E) (hne : C.Nonempty) (hc : IsCompact C)
    (hconv : Convex ℝ C) (T : C → C) (hT : Continuous T) :
    ∃ x : C, T x = x :=
  VariationalNotes.FixedPoints.brouwer_compact_convex E C hne hc hconv T hT

end FourVolumeAnalysis.AN17
