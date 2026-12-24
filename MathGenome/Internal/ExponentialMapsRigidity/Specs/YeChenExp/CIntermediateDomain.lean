import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Planar

open Set D12Complex

namespace Specs.YeChenExp.CIntermediateDomain

/-- Two strictly nested proper simply connected plane domains with a common
mark at zero admit a strictly intermediate simply connected domain. -/
def exists_intermediate_simplyConnected_domain_type : Prop :=
  ∀ U V : Set ℂ, IsDomain U → IsDomain V → U ≠ univ →
    SimplyConnectedSpace U → SimplyConnectedSpace V → (0 : ℂ) ∈ V → V ⊂ U →
    ∃ W : Set ℂ, IsDomain W ∧ SimplyConnectedSpace W ∧
      (0 : ℂ) ∈ W ∧ V ⊂ W ∧ W ⊂ U

end Specs.YeChenExp.CIntermediateDomain
