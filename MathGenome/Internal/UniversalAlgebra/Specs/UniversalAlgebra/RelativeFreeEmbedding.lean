import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel

universe u

namespace UniversalAlgebra.RelativeFreeEmbeddingSpec

/-- The relative free quotient embeds into a small product of members of the class.
The family can be empty exactly when the quotient has only one element. -/
def ExistsProductEmbeddingType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop),
    Nonempty (Term S X) →
      ∃ (I : Type u) (A : I → NonemptyAlg.{u, u} S),
        (∀ i, K (A i)) ∧
        (IsEmpty I ↔ Subsingleton (RelativeFreeKernelSpec.carrierValue K X)) ∧
        Nonempty (HomomorphismSpec.embeddingValue (RelativeFreeKernelSpec.algebraValue K X)
          (ProductSpec.nonemptyProductValue A).val.algebra)

end UniversalAlgebra.RelativeFreeEmbeddingSpec

universe s w x

namespace UniversalAlgebra.SetRelativeFreeEmbeddingSpec

open SetRelativeFreeSpec

def IndexType := ∀ {S : Signature.{s}} (K : SetAlgClass.{s,w} S) (X : Type x),
  Type (max s x)

def index : IndexType := fun K X => {pq : Term _ X × Term _ X //
  ¬ identityCongruence K X pq.1 pq.2}

def ExistsProductEmbeddingType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s,w} S)
    [Small.{w} (Term S X)], Nonempty (Term S X) →
    ∃ A : index K X → SetAlg.{s,w} S,
      (∀ i, K (A i)) ∧ (IsEmpty (index K X) ↔ Subsingleton (Carrier K X)) ∧
      Nonempty (HomomorphismSpec.embeddingValue (algebra K X)
        (ProductSpec.algebraValue (fun i => (A i).algebra)))

/-- The original separating models form a family on an actual set index. -/
def ExistsSetProductEmbeddingType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s,w} S)
    [Small.{w} S.Symbol] [Small.{w} X], Nonempty (Term S X) →
    ∃ (I G : ZFSet.{w}) (A : SetElements I → SetAlg.{s,w} S),
      SetAlgebraSpec.setGraph I (fun i => SetAlgebraSpec.modelCode (A i)) = G ∧
      (∀ i, K (A i)) ∧
      (IsEmpty (SetElements I) ↔ Subsingleton (Carrier K X)) ∧
      Nonempty (HomomorphismSpec.embeddingValue (algebra K X)
        (ProductSpec.algebraValue (fun i => (A i).algebra)))

end UniversalAlgebra.SetRelativeFreeEmbeddingSpec
