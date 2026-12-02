import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainIntersection
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.CongruenceBridge

/-! Independent specifications for SA13. -/

namespace TopicsUA.CSP.Strong.ComparingCongruencesSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open ChainIntersectionSpec (dividingMeet)
open Bridges.Spec (congruenceGraph quotientPairMap)

universe s u

/-- Comparison in the ambient congruence lattice and on the subalgebra at the
bottom of the chosen chain. The premise concerns the set image of the
restriction of `δ` on the two quotient coordinates. -/
def compareCongruences : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B : Set A} (chain : StepsSpec.Chain M () B Set.univ) {σ δ : Congruence M},
    StepsSpec.divides () σ B →
    quotientPairMap σ σ '' (congruenceGraph δ ∩ (B ×ˢ B)) ≠
      StepsSpec.quotientImage σ B ×ˢ StepsSpec.quotientImage σ B →
    let ω := dividingMeet chain
    (δ ⊓ ω ≤ σ) ∧
      (δ ⊔ (σ ⊓ ω)) ⊓ ω = σ ⊓ ω ∧
      (∀ a b : B, δ a.val b.val → σ a.val b.val) ∧
      (∀ a b : B, (δ ⊔ (σ ⊓ ω)) a.val b.val ↔ σ a.val b.val)

/-- The independent bridge conclusion of SA13. -/
def bridgeDiagonal : Prop :=
  CongruenceBridgeSpec.existsBridgeOfInfEq.{s, u}

end TopicsUA.CSP.Strong.ComparingCongruencesSpec
