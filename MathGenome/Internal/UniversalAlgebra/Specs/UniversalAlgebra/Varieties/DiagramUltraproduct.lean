import Mathlib.Data.Finset.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.OperationDiagram
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Ultraproduct

universe s u w

namespace UniversalAlgebra

/-- A finite subset of the positive operation diagram. -/
abbrev FiniteOperationSubdiagram {S : Signature.{s}} (A : NonemptyAlg.{s, u} S) :=
  {d : Finset (Term S A.val.Carrier × Term S A.val.Carrier) //
    (d : Set _) ⊆ OperationDiagramSpec.diagramValue A}

namespace DiagramUltraproductSpec

open SetAlgebraSpec (modelCode setGraph)

def HasSeparatingRealizations {S : Signature.{s}} (A : NonemptyAlg.{s, u} S)
    (K : SetAlgClass.{s, w} S) (a b : A.val.Carrier) : Prop :=
  ∀ d : FiniteOperationSubdiagram A,
    ∃ B : SetAlg.{s, w} S, K B ∧ ∃ v : A.val.Carrier → B.Carrier,
      (∀ e ∈ d.val, TermSyntaxSpec.evalValue B.algebra v e.1 =
        TermSyntaxSpec.evalValue B.algebra v e.2) ∧ v a ≠ v b

/-- Separation on the native index of finite subdiagrams. -/
def SeparatesPair : Prop :=
  ∀ {S : Signature.{s}} (A : NonemptyAlg.{s, u} S) (K : SetAlgClass.{s, w} S)
    (a b : A.val.Carrier), a ≠ b → HasSeparatingRealizations A K a b →
    ∃ (B : FiniteOperationSubdiagram A → SetAlg.{s, w} S)
      (U : Ultrafilter (FiniteOperationSubdiagram A)),
      (∀ d, K (B d)) ∧
        ∃ f : Hom A.val.algebra (UltraproductSpec.algebraValue (fun d => (B d).algebra) U),
          f a ≠ f b

/-- Separation on an actual set index, with a graph of the original factors and an
algebra isomorphism from the ultraproduct to a set algebra. -/
def SeparatesPairOnSet : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (A : NonemptyAlg.{s, u} S)
    [Small.{w} A.val.Carrier] (K : SetAlgClass.{s, w} S)
    (a b : A.val.Carrier), a ≠ b → HasSeparatingRealizations A K a b →
    ∃ (I : ZFSet.{w}) (_ : SetElements I ≃ FiniteOperationSubdiagram A)
      (B : SetElements I → SetAlg.{s, w} S) (U : Ultrafilter (SetElements I))
      (G : ZFSet.{w}) (C : SetAlg.{s, w} S),
      (∀ i, K (B i)) ∧
      setGraph I (fun i => modelCode (B i)) = G ∧
      (∃! B' : SetElements I → SetAlg.{s, w} S, setGraph I (fun i => modelCode (B' i)) = G) ∧
      Nonempty (AlgIso (UltraproductSpec.algebraValue (fun i => (B i).algebra) U) C.algebra) ∧
      ∃ f : Hom A.val.algebra C.algebra, f a ≠ f b

end DiagramUltraproductSpec
end UniversalAlgebra
