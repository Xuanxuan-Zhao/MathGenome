import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Transport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C01_04
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra
import Mathlib.Data.Set.Image

open UniversalAlgebra UniversalAlgebra.QuotientAlgebraSpec

universe s u v

namespace JointFoundations.FND01.TransportSpec

def closedSubsets : Prop :=
  ∀ {S : Signature.{s}} {X : Type u} {Y : Type v} (e : X ≃ Y) (A : Algebra S X),
    ∃ F : Subuniverse A ≃ Subuniverse (operationsValue e A),
      (∀ U, (F U).val = e '' U.val) ∧
      (∀ V, (F.symm V).val = e ⁻¹' V.val) ∧
      (∀ U V, U.val ⊆ V.val → (F U).val ⊆ (F V).val) ∧
      (∀ U V, U.val ⊆ V.val → (F.symm U).val ⊆ (F.symm V).val)

def compatibleQuotients : Prop :=
  ∀ {S : Signature.{s}} {X : Type u} {Y : Type v} (e : X ≃ Y) (A : Algebra S X)
    (R : Congruence A),
    ∃ T : Congruence (operationsValue e A), T.r = Relations.transport e R.r ∧
      ∃ E : AlgIso (quotientAlgebraValue R) (quotientAlgebraValue T),
        (∀ x, E (Quotient.mk R.toSetoid x) = Quotient.mk T.toSetoid (e x)) ∧
        (∀ y, E.toEquiv.symm (Quotient.mk T.toSetoid y) = Quotient.mk R.toSetoid (e.symm y))

end JointFoundations.FND01.TransportSpec
