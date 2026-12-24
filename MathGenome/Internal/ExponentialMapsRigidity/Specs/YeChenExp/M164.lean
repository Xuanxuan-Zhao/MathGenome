import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCap

namespace Specs.YeChenExp.M164

open MCap

/-- Proposition 16.4. Under the common source-disk hypotheses of §16.2,
there is no cap of simultaneous univalence with disjoint images. -/
def source_no_forbidden_cap_type : Prop :=
  ∀ c μ Γ U r m H G₀, ¬ HasForbiddenCap c μ Γ U r m H G₀

end Specs.YeChenExp.M164
