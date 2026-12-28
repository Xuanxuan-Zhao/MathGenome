import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PseudoLimits

namespace JointFoundations.FND03.Valued
universe u v

def ImmediateIntermediate {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (A : ValuationSubring K) (B : ValuationSubring L) (H : IntermediateField K L) : Prop :=
  ∃ h : IsValuedEmbedding A (B.comap H.val.toRingHom) (algebraMap K H), Immediate h

namespace Laws
def maximal_immediate : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∃ H : IntermediateField K L, Maximal (ImmediateIntermediate A B) H

def maximal_immediate_henselian : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∀ H : IntermediateField K L, Maximal (ImmediateIntermediate A B) H →
      Henselian (B.comap H.val.toRingHom)
end Laws
end JointFoundations.FND03.Valued
