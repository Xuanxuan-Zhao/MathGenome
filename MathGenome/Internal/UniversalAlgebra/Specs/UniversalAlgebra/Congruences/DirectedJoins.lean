import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import Mathlib.Order.Directed

universe s u

namespace UniversalAlgebra.CongruenceDirectedJoinsSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

def SSupRelIffOfDirectedOnType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {C : Set (Congruence M)},
    C.Nonempty → DirectedOn (· ≤ ·) C →
      ∀ a b : A, sSup C a b ↔ ∃ θ ∈ C, θ a b

end UniversalAlgebra.CongruenceDirectedJoinsSpec
