import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.FiniteProjectionAssignments
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

namespace TopicsUA.Tame.ProjectionInterpretationSpec

open UniversalAlgebra

universe s w

/-- TC11. A single Boolean projection algebra realizes every identity of the
common idempotent term operations, with the original projections fixed. The
identities may contain arbitrary compositions in their finite contexts. -/
def projectionInterpretation : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    K.IsVariety → K.IsLocallyFinite →
    (¬ ∃ (n : Nat) (t : Term S (Fin n)), TaylorIdentitySpec.taylorTermIn K t) →
    ∃ pick : ProjectionAssignment K,
      (∀ (n : Nat) (i : Fin n), pick n (idempotentProjection K i) = i) ∧
      ∀ e : ContextualIdentity (idempotentTermSignature K),
        ValidIdempotentIdentity K e →
        (projectionAlgebra K pick).SatisfiesContextualIdentity e

end TopicsUA.Tame.ProjectionInterpretationSpec
