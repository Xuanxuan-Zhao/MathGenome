import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

namespace TopicsUA.CSP.CenterAbsorptionSpec

universe u

/-- A nonempty center of a finite special WNU algebra absorbs via a term
in the designated operation. -/
def centerAbsorbs : Prop :=
  ∀ {A : Type u} {n : Nat} [Finite A] (w : (Fin n → A) → A) (C : Set A),
    CentersSpec.oneOperationCenter w C → C.Nonempty →
      AbsorptionSpec.absorbs (OperationIdentitiesSpec.algebra w) C

end TopicsUA.CSP.CenterAbsorptionSpec
