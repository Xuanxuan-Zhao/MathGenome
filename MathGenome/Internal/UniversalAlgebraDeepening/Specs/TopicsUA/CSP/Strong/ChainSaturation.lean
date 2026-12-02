import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice

/-! The saturation assertion of SA04 in the common one-operation signature. -/

namespace TopicsUA.CSP.Strong.ChainSaturationSpec

open UniversalAlgebra

universe u

/-- The intersection of all dividing congruences used strictly before step `i`.
The empty intersection is the universal congruence. -/
def earlierDividingMeet {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (OperationIdentitiesSpec.signature n) A}
    {C B : Set A} (chain : StepsSpec.Chain M () C B) (i : Fin chain.length) :
    Congruence M :=
  sInf {η | ∃ j : Fin chain.length, j < i ∧ chain.label j = .D η}

/-- At a dividing step of a chain from the ambient algebra, the saturation of
the final domain meets either every class of the parent or just the selected
class. In the latter case the indicated intersection is below the divider. -/
def saturationAtDividingStep : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (OperationIdentitiesSpec.signature n) A} {C : Set A}
    (chain : StepsSpec.Chain M () C Set.univ) (i : Fin chain.length)
    {σ : Congruence M}, chain.label i = .D σ → ∀ δ : Congruence M,
      let H := chain.domain i.castSucc
      let L := chain.domain i.succ
      let P := StepsSpec.quotientImage σ (StepsSpec.saturation δ C ∩ H)
      (P = StepsSpec.quotientImage σ H ∨ P = StepsSpec.quotientImage σ L) ∧
        (P = StepsSpec.quotientImage σ L → δ ⊓ earlierDividingMeet chain i ≤ σ)

end TopicsUA.CSP.Strong.ChainSaturationSpec
