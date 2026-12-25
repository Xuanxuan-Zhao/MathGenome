import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Choose
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Interpolation

namespace Specs.JointGeometry.GEO02.Last

open _root_.Specs.JointGeometry.Residual
open _root_.Specs.JointGeometry.GEO02.Interpolation

universe u

/-- For a nonzero residual after (n) cuts, the same last form is a unit on
the degree-zero chart and gives the homogeneous certificate of degree (m+d-1). -/
def lastHypersurfaceType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n d : ℕ}
    {V : Submodule K (S K n)} {G : List (S K n)},
    Admissible d V G → NoChartZero V → G.length = n → I G n ≠ ⊤ →
    let H := I G n
    let m := degree (quotientMap H)
    0 < m ∧ ∃ g ∈ V,
      IsUnit ((chartMap H (t K n)).rangeRestrict g) ∧
      t K n ^ (m + d - 1) ∈ H ⊔ Ideal.span {g}

end Specs.JointGeometry.GEO02.Last
