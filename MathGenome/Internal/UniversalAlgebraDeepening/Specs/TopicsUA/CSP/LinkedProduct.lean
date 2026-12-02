import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent specification for CS11. -/

namespace TopicsUA.CSP.LinkedProductSpec

open UniversalAlgebra

universe s u v

/-- A linked subdirect compatible relation on absorption-free finite Taylor
algebras with a common Taylor term is the full product. -/
def linkedProduct : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    [Finite A] [Finite B] [Nonempty A] [Nonempty B]
    (M : Algebra S A) (N : Algebra S B) (R : Set (A × B)),
    AbsorptionSpec.idempotentAlgebra M →
    AbsorptionSpec.idempotentAlgebra N →
    AbsorptionSpec.commonTaylor M N →
    (∀ U : Set A, AbsorptionSpec.absorbs M U → U = Set.univ) →
    (∀ V : Set B, AbsorptionSpec.absorbs N V → V = Set.univ) →
    AbsorptionSpec.compatible M N R →
    AbsorptionSpec.subdirect R →
    AbsorptionSpec.linked R →
    R = Set.univ

end TopicsUA.CSP.LinkedProductSpec
