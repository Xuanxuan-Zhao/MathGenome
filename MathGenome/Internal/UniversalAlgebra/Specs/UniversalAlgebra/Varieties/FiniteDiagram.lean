import Mathlib.Data.Set.Finite.Basic
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.OperationDiagram
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.QuasiIdentitySemantics

universe s u w

namespace UniversalAlgebra.FiniteDiagramSpec

/-- Every finite part of the operation diagram can be realized in an original
member of the class, with a full assignment separating the specified names. -/
def ExistsFiniteDiagramWitnessType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (A : NonemptyAlg.{s, u} S),
    (∀ q : QuasiIdentity S,
      (∀ B : SetAlg.{s, w} S, K B →
        QuasiIdentitySemanticsSpec.satisfiesQuasiIdentityValue B.algebra q) →
      QuasiIdentitySemanticsSpec.satisfiesQuasiIdentityValue A.val.algebra q) →
    ∀ a b : A.val.Carrier, a ≠ b →
      ∀ d : Set (Term S A.val.Carrier × Term S A.val.Carrier),
        d.Finite → d ⊆ OperationDiagramSpec.diagramValue A →
        ∃ B : SetAlg.{s, w} S, K B ∧
          ∃ v : A.val.Carrier → B.Carrier,
            (∀ e ∈ d, TermSyntaxSpec.evalValue B.algebra v e.1 =
              TermSyntaxSpec.evalValue B.algebra v e.2) ∧ v a ≠ v b

end UniversalAlgebra.FiniteDiagramSpec
