import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Ultraproduct

universe s w

namespace UniversalAlgebra.JonssonLemmaSpec

def UltraproductForm : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    SetTermConditionsSpec.classDistributiveValue (SetVarietyOperatorSpec.hspValue K) →
    ∀ (A : SetAlg.{s, w} S), SetVarietyOperatorSpec.hspValue K A →
    @SubdirectClassificationSpec.subdirectlyIrreducibleValue S A.Carrier A.nonempty A.algebra →
    ∃ (J : ZFSet.{w}) (_ : Nonempty (↥J)) (F : ↥J → SetAlg.{s, w} S) (_ : ∀ i, K (F i))
      (U : Ultrafilter (↥J))
      (B : Subalgebra (UltraproductSpec.algebraValue (fun i => (F i).algebra) U)),
      ∃ f : Hom (SubuniverseSpec.restrictedAlgebraValue B.val.property) A.algebra,
        Function.Surjective f

def FiniteForm : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S),
    SetTermConditionsSpec.classDistributiveValue (SetVarietyOperatorSpec.hspValue K) →
    Set.Finite K → (∀ C, K C → Finite C.Carrier) →
    ∀ (A : SetAlg.{s, w} S), SetVarietyOperatorSpec.hspValue K A →
    @SubdirectClassificationSpec.subdirectlyIrreducibleValue S A.Carrier A.nonempty A.algebra →
    ∃ C, K C ∧ ∃ B : Subalgebra C.algebra,
      ∃ f : Hom (SubuniverseSpec.restrictedAlgebraValue B.val.property) A.algebra,
        Function.Surjective f

def EmptyClassVacuity : Prop :=
  ∀ {S : Signature.{s}} (A : SetAlg.{s, w} S),
    SetVarietyOperatorSpec.hspValue (fun _ => False) A → Subsingleton A.Carrier

end UniversalAlgebra.JonssonLemmaSpec
