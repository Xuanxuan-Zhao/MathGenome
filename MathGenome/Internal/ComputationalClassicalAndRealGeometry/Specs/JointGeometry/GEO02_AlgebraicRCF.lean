import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import Mathlib.FieldTheory.IsRealClosed.Basic

namespace JointGeometry.Specs

/-- The ordered field of real numbers algebraic over `ℚ` is real closed. -/
def realAlgebraicIsRealClosedStatement : Prop :=
  IsRealClosed RealAlgebraic

/-- The canonical inclusion into the reals preserves the strict order. -/
def realAlgebraicInclusionStatement : Prop :=
  StrictMono (algebraMap RealAlgebraic ℝ)

end JointGeometry.Specs
