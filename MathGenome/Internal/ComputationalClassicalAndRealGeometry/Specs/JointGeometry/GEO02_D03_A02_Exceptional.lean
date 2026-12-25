import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Line
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Last

namespace Specs.JointGeometry.Exceptional

open Residual Line

universe u

/-- The exceptional case of the homogeneous certificate bound. The indices
`j` and `i` correspond to cuts `n-1` and `n`, respectively. -/
def exceptionalPowerType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n d : ℕ}
    {V : Submodule K (S K n)} {G : List (S K n)},
    2 ≤ n → 3 ≤ d → Admissible d V G → NoChartZero V →
    G.length = n → I G n ≠ ⊤ →
    ∀ (j i : Fin G.length) (s : ∀ q : Fin G.length, Finset (Ideal (B G q))),
      j.val + 2 = n → i.val + 1 = n → ExceptionalPattern G j s →
      IsDecomposition (cutIdeal G i) (s i) →
      t K n ^ (d ^ n) ∈ Ideal.span (V : Set (S K n))

end Specs.JointGeometry.Exceptional
