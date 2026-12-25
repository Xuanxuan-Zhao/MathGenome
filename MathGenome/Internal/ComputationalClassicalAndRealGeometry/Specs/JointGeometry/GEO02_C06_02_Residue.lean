import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IndexDefs
import Mathlib.Algebra.Polynomial.Derivative

namespace Specs.JointGeometry.GEO02_C06_02_Residue

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs

/-- The local Cauchy index of the weighted logarithmic derivative at any real point.
At a root shared with the weight the contribution is zero. -/
def LocalIndexMulDerivative : Prop :=
  ∀ (P Q : ℝ[X]) (r : ℝ), P ≠ 0 →
    localIndex (Q * P.derivative) P r =
      if P.eval r = 0 then (SignType.sign (Q.eval r) : ℤ) else 0

end Specs.JointGeometry.GEO02_C06_02_Residue
