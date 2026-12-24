import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClLattes

namespace YeChenII.ClForwardSpec

/-- A nonzero bounded invariant Julia differential forces a flexible Lattès
presentation of the original rational map. -/
def cl_forward_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : RatdefsSpec.Rat d)
    (v : CoefficientSpec.SphereCoefficient Set.univ),
    FieldsSpec.JuliaField hd f v → v ≠ 0 → ClLattesSpec.FlexibleLattes f

end YeChenII.ClForwardSpec
