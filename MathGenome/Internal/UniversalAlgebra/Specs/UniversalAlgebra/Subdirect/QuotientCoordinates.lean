import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Coordinates

universe s w u v

namespace UniversalAlgebra.QuotientCoordinatesSpec

open HomomorphismSpec KernelSpec ProductSpec QuotientAlgebraSpec SubdirectCoordinatesSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

variable {S : Signature.{s}} {I : Type w} {A : Type u} {M : Algebra S A}

def QuotientProductMapType :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {M : Algebra S A}
    (θ : I → Congruence M), Hom M (algebraValue (fun i => quotientAlgebraValue (θ i)))

def quotientProductMapValue (θ : I → Congruence M) :
    Hom M (algebraValue (fun i => quotientAlgebraValue (θ i))) :=
  liftValue (fun i => quotientMapValue (θ i))

def SubdirectIff : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {M : Algebra S A}
    [Nonempty A] (θ : I → Congruence M),
    isSubdirectEmbeddingValue (quotientProductMapValue θ) ↔ (⨅ i, θ i) = ⊥

def EmptyIndexIff : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {M : Algebra S A}
    [Nonempty A] [IsEmpty I] (θ : I → Congruence M),
    isSubdirectEmbeddingValue (quotientProductMapValue θ) ↔ Subsingleton A

def Reconstruction : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} [Nonempty A]
    (f : Hom M (algebraValue N)), isSubdirectEmbeddingValue f →
    let θ := fun i => kernelValue (compValue (projectionValue N i) f)
    (⨅ i, θ i) = ⊥ ∧
    ∃ e : ∀ i, AlgIso (quotientAlgebraValue (θ i)) (N i),
      (∀ i a, e i (quotientMapValue (θ i) a) = f a i) ∧
      ∃ E : AlgIso (algebraValue (fun i => quotientAlgebraValue (θ i))) (algebraValue N),
        (∀ q i, E q i = e i (q i)) ∧ compValue (isoHomValue E) (quotientProductMapValue θ) = f

end UniversalAlgebra.QuotientCoordinatesSpec
