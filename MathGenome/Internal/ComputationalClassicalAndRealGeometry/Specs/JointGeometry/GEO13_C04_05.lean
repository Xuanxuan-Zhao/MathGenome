import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Triangulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CoverComplex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Pure

namespace Specs.JointGeometry.GEO13_C04_05

open GEO13_OMin GEO13_Dimension CoverDimension
open _root_.JointGeometry.OrderedRing

/-- On a nonempty compact real semialgebraic set, both dimensions have
the same finite value. Real closedness is established for the actual field of reals. -/
def realDimensionStatement : Prop :=
  ∃ h : IsRealClosed ℝ, letI := h
    ∀ {n : ℕ} (A : Set (Fin n → ℝ)), IsSemialgebraic A →
      ∀ (hc : IsCompact A) (hne : A.Nonempty),
        letI := isCompact_iff_compactSpace.mp hc
        letI := hne.to_subtype
        ∃ d : ℕ, intrinsicDimension (pureExpansion ℝ) A = (d : WithBot ℕ) ∧
          dimensionValue A = (d : ℕ∞)

end Specs.JointGeometry.GEO13_C04_05
