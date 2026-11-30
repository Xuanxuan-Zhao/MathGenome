import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Ultraproduct

universe s w u

namespace UniversalAlgebra.FiniteUltraproductSpec

/-- Exactly one member of the finite set occurs on an ultrafilter member, and the
ultraproduct is isomorphic to that member. -/
def ExistsUniqueFactor : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} [Nonempty I]
    (U : Ultrafilter I) (K : I → NonemptyAlg.{s, u} S)
    (C : Set (NonemptyAlg.{s, u} S)),
    C.Finite →
    (∀ B ∈ C, Finite B.val.Carrier) →
    (∀ i, K i ∈ C) →
    ∃ B ∈ C, {i | K i = B} ∈ U ∧
      (∀ D ∈ C, {i | K i = D} ∈ U → D = B) ∧
      Nonempty (AlgIso (UltraproductSpec.nonemptyAlgebraValue K U).val.algebra B.val.algebra)

end UniversalAlgebra.FiniteUltraproductSpec
