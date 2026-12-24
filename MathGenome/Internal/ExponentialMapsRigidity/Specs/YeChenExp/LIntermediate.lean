import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LComponentData

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.LIntermediate

open Limits Scales LReturns

/-- An effective intermediate iterate with a moving input and output limiting
inside the same return component converges there to a return-group element. -/
def intermediateIterate_returnLimit_type : Prop :=
  ∀ {c μ U r d a j z x y}, LComponentData.LComponentData c μ U r d a →
    j ∈ effectiveTimes c U r →
    let A := returnComponent c U r d a
    x ∈ A → y ∈ A →
    Tendsto z (freeFilter U) (𝓝 x) →
    Tendsto (fun n => rescaledIterate c r j n (z n)) (freeFilter U) (𝓝 y) →
    ∃ H : returnGroup c U r A,
      TendstoLocallyUniformlyOn (rescaledIterate c r j)
        (LAut.toPlaneMap (H : LAut.Aut A)) (freeFilter U) A

end Specs.YeChenExp.LIntermediate
