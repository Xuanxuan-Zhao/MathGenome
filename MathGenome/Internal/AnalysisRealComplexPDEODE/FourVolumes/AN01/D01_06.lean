import MathGenome.Internal.RealAnalysis.D11.Ch12.AcBasic
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_06

namespace FourVolumes.AN01

/-- Absolute continuity in AN-01, Definition 3.2, with disjoint open intervals
and both endpoints tested in the closed interval. -/
def AC (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  D11.Ch12.AbsolutelyContinuousOnInterval F a b

/-- The open interval test agrees with Mathlib's convention, including when a = b. -/
theorem ac_iff_library {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    AC F a b ↔ _root_.AbsolutelyContinuousOnInterval F a b :=
  D11.Ch12.AcBasic.library_iff hab

end FourVolumes.AN01
