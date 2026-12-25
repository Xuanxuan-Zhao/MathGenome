import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Frobenius

noncomputable section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Frobenius.Geometry

open Specs.JointGeometry.ShortWeierstrass.Cubic (chartRatio originValue)
open Specs.JointGeometry.PlaneCurve (standardOpen)

attribute [local instance] Classical.decEq

/-- Frobenius preserves the affine chart and pulls the local coordinate at infinity
back to its q-th power. -/
def OriginChartAction {k : Type u} [Field k] [Fintype k] {E : Data k}
    (π : Endomorphism (geometric E)) : Prop :=
  let W := geometric E
  let U := standardOpen (planeCurve W) 1
  let V := standardOpen (planeCurve W) 2
  let o := originValue W
  V ≤ π.hom ⁻¹ᵁ V ∧
    ∀ hx : o ∈ U, ∃ hy : π.hom o ∈ U,
      π.hom.stalkMap o ((scheme W).presheaf.germ U (π.hom o) hy (chartRatio W 1 0)) =
        ((scheme W).presheaf.germ U o hx (chartRatio W 1 0)) ^ Fintype.card k

def OriginChartActionSpec : Prop :=
  ∀ {k : Type u} [Field k] [Fintype k], 3 < ringChar k →
    ∀ {E : Data k} (π : Endomorphism (geometric E)),
      IsCoordinateFrobenius π → OriginChartAction π

end Specs.JointGeometry.ShortWeierstrass.Frobenius.Geometry
