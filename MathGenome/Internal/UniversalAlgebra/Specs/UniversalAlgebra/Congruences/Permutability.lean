import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u

namespace UniversalAlgebra.PermutabilitySpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

/-- The two composites agree precisely when the first is contained in the second. -/
def PermutesIffCompLeType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α β : Congruence M),
    TermConditionsSpec.permutesValue α β ↔
      (∀ ⦃a c : A⦄, Relation.Comp α.r β.r a c → Relation.Comp β.r α.r a c)

/-- Permutability is equivalent to the composite being the lattice join as a relation. -/
def PermutesIffCompEqSupType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α β : Congruence M),
    TermConditionsSpec.permutesValue α β ↔ Relation.Comp α.r β.r = (α ⊔ β).r

end UniversalAlgebra.PermutabilitySpec
