import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import Mathlib.Order.Filter.Ultrafilter.Basic

universe s w v

namespace UniversalAlgebra.CoordinateUltrafilterSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

/-- The congruence on a product subalgebra obtained by retaining a set of coordinates. -/
def CoordinateKernelType :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M)),
    Set I → Congruence (SubuniverseSpec.restrictedAlgebraValue B.val.property)

def coordinateKernelValue : CoordinateKernelType.{s, w, v} :=
  fun M B J =>
    KernelSpec.kernelValue (ProductSpec.liftValue (fun i : J =>
      HomomorphismSpec.compValue (ProductSpec.projectionValue M i.val)
        (SubuniverseSpec.inclusionValue B.val.property)))

def CoordinateKernelIff : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M))
    (J : Set I) (b c : B.val.val),
    coordinateKernelValue M B J b c ↔ ∀ i ∈ J, b.val i = c.val i

def CoordinateKernelEmpty : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M)),
    coordinateKernelValue M B ∅ = ⊤

def CoordinateKernelUniv : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M)),
    coordinateKernelValue M B Set.univ = ⊥

def CoordinateKernelUnion : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M))
    (J L : Set I),
    coordinateKernelValue M B (J ∪ L) =
      coordinateKernelValue M B J ⊓ coordinateKernelValue M B L

def ExistsCoordinateUltrafilter : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {A : I → Type v}
    (M : ∀ i, Algebra S (A i)) (B : Subalgebra (ProductSpec.algebraValue M))
    [Nonempty I] [∀ i, Nonempty (A i)],
    TermConditionsSpec.algebraDistributiveValue
      (SubuniverseSpec.restrictedAlgebraValue B.val.property) →
    ∀ θ : Congruence (SubuniverseSpec.restrictedAlgebraValue B.val.property),
      θ < ⊤ → SubdirectClassificationSpec.completelyMeetIrreducibleValue θ →
      ∃ U : Ultrafilter I, ∀ J : Set I, J ∈ U → coordinateKernelValue M B J ≤ θ

end UniversalAlgebra.CoordinateUltrafilterSpec
