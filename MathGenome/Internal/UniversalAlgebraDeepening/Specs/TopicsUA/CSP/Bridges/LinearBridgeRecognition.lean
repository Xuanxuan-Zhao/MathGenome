import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.CommonPrimeOnBridgeBlocks

/-! V204, recognition of linear irreducible congruences by self-bridges. -/

namespace TopicsUA.CSP.Bridges.LinearBridgeRecognitionSpec

open UniversalAlgebra
open CommonPrimeOnBridgeBlocksSpec (Block BlockEquations)

universe u

def linearBridgeRecognition : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w))
    (ω : Set (A × A)) (R : Set ((A × A) × (A × A))),
    OperationIdentitiesSpec.specialWNU w →
    Spec.IsLeastExtension σ ω → Spec.IsBridge σ σ R →
    Spec.congruenceGraph σ ⊂ Spec.diagonal R →
    (∃ θ : Congruence (OperationIdentitiesSpec.algebra w), Spec.congruenceGraph θ = ω) ∧
    ∃ T : Set ((A × A) × (A × A)), Spec.IsBridge σ σ T ∧
      Spec.leftProjection T = ω ∧ Spec.rightProjection T = ω ∧
      Spec.IsPairwiseReflexive T ω ∧
      (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧
      ω ⊆ Spec.diagonal T ∧
      let U := Spec.quotientPairMap σ σ '' ω
      let N := Spec.quotientBridgeMap σ σ '' T
      ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
        ∀ q : Quotient σ.toSetoid, ∃ G : AddCommGroup (Block U q),
          letI : AddCommGroup (Block U q) := G
          Nonempty (Module (ZMod p) (Block U q)) ∧
            BlockEquations (σ.quotientAlgebra.op ()) U N q

end TopicsUA.CSP.Bridges.LinearBridgeRecognitionSpec
