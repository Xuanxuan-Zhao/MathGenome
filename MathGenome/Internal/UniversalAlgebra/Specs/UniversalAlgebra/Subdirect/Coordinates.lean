import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products

universe s w u v

namespace UniversalAlgebra.SubdirectCoordinatesSpec

open ProductSpec HomomorphismSpec HomomorphismImageSpec KernelSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

variable {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
  {M : Algebra S A} {N : ∀ i, Algebra S (B i)}

def IsSubdirectEmbeddingType :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)}, Hom M (algebraValue N) → Prop

def isSubdirectEmbeddingValue (f : Hom M (algebraValue N)) : Prop :=
  Function.Injective f ∧ ∀ i, Function.Surjective (compValue (projectionValue N i) f)

def IsSubdirectProductType :=
  ∀ {S : Signature.{s}} {I : Type w} {B : I → Type v}
    {N : ∀ i, Algebra S (B i)}, Subalgebra (algebraValue N) → Prop

def isSubdirectProductValue (U : Subalgebra (algebraValue N)) : Prop :=
  ∀ i, Function.Surjective
    (compValue (projectionValue N i) (SubuniverseSpec.inclusionValue U.val.property))

def CoordinateLift : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} (f : ∀ i, Hom M (N i)),
    (∀ a i, liftValue f a i = f i a) ∧
    (∃! g : Hom M (algebraValue N), ∀ i, compValue (projectionValue N i) g = f i) ∧
    (Function.Injective (liftValue f) ↔ ∀ ⦃a b : A⦄, a ≠ b → ∃ i, f i a ≠ f i b)

def CoordinateKernel : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} (f : ∀ i, Hom M (N i)),
    kernelValue (liftValue f) = ⨅ i, kernelValue (f i)

def CoordinateSubdirectEmbedding : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} (f : ∀ i, Hom M (N i)),
    isSubdirectEmbeddingValue (liftValue f) ↔
      (∀ ⦃a b : A⦄, a ≠ b → ∃ i, f i a ≠ f i b) ∧
      (∀ i, Function.Surjective (f i))

def RangeSubdirectIff : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} [Nonempty A]
    (f : Hom M (algebraValue N)),
    isSubdirectProductValue (rangeSubalgebraValue f) ↔
      ∀ i, Function.Surjective (compValue (projectionValue N i) f)

def SubdirectRange : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} {N : ∀ i, Algebra S (B i)} [Nonempty A]
    (f : Hom M (algebraValue N)), isSubdirectEmbeddingValue f →
    isSubdirectProductValue (rangeSubalgebraValue f) ∧
      ∃ e : AlgIso M (rangeAlgebraValue f), isoHomValue e = toRangeValue f

def EmptyCoordinates : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
    {M : Algebra S A} [IsEmpty I] (N : ∀ i, Algebra S (B i)),
    (Nonempty (∀ i, B i) ∧ Subsingleton (∀ i, B i)) ∧
    (∃! _ : Hom M (algebraValue N), True) ∧
    (∀ f : Hom M (algebraValue N), ∀ i,
      Function.Surjective (compValue (projectionValue N i) f))

end UniversalAlgebra.SubdirectCoordinatesSpec
