import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Residual
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Specs.JointGeometry.GEO02

open _root_.Specs.JointGeometry.Residual

universe u

/-- The homogeneous degree bound for a unit certificate on the chart (t=1). -/
def homogeneousUnitCertificateType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n d : ℕ}
    {V : Submodule K (S K n)},
    2 ≤ n → 3 ≤ d → V ≤ degreePiece K n d → NoChartZero V →
    t K n ^ (d ^ n) ∈ Ideal.span (V : Set (S K n))

end Specs.JointGeometry.GEO02
