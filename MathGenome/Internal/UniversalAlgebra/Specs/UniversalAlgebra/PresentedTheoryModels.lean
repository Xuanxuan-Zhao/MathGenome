import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereModelCoordinates
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentedLawvereTheory

universe s v

open CategoryTheory
open _root_.UniversalAlgebra.PresentedLawvereTheorySpec

namespace UniversalAlgebra.PresentedTheoryModelsSpec

open _root_.UniversalAlgebra.EquationalSetAlgebraSpec (objectValue categoryValue forgetValue)
open Specs.UniversalAlgebra.LawvereModelCoordinates (Carrier coordinates chosenPower chosenPowerEquiv)

local instance (S : Signature.{s}) (E : Set (ContextualTermQuotientSpec.Equation S)) :
    Category.{v} (objectValue.{s, v} S E) := categoryValue S E

/-- The comparison with the presented theory, together with the action of the two
functors on term operations and the empty-carrier criterion. -/
def ModelEquivalence : Prop :=
  ∀ (S : Signature.{s}) (E : Set (ContextualTermQuotientSpec.Equation S)),
    ∃ (L : LawvereTheory.{s}) (h : L.Hom = Arrow S E),
      IsPresentation S E L ∧
      ∃ (e : objectValue.{s, v} S E ≌ _root_.Specs.UniversalAlgebra.LawvereTheory.model.{s, v} L)
        (_ : e.functor ⋙ _root_.Specs.UniversalAlgebra.LawvereTheory.underlying L ≅ forgetValue S E)
        (hObj : ∀ (A : objectValue S E) (n : Nat),
          (e.functor.obj A).obj.obj (L.obj n) = chosenPower A.val.Carrier n)
        (hCarrier : ∀ M, (e.inverse.obj M).val.Carrier = Carrier M),
        (∀ (A : objectValue S E) (n m : Nat) (p : Fin m → Term S (Fin n))
          (a : Fin n → A.val.Carrier),
          cast (hObj A m)
            ((e.functor.obj A).obj.map
              (show L.obj n ⟶ L.obj m from cast (congrFun (congrFun h n) m).symm (ofTerms p))
              (cast (hObj A n).symm (chosenPowerEquiv A.val.Carrier n a))) =
            chosenPowerEquiv A.val.Carrier m
              (fun i => TermSyntaxSpec.evalValue A.val.algebra a (p i))) ∧
        (∀ (M : _root_.Specs.UniversalAlgebra.LawvereTheory.model L) (n : Nat) (p : Term S (Fin n))
          (x : M.obj.obj (L.obj n)),
          cast (hCarrier M)
            (TermSyntaxSpec.evalValue (e.inverse.obj M).val.algebra
              (fun i => cast (hCarrier M).symm (coordinates M n x i)) p) =
            M.obj.map
              (show L.obj n ⟶ L.obj 1 from
                cast (congrFun (congrFun h n) 1).symm (ofTerms fun _ => p)) x) ∧
        (∀ (X : Type v) [IsEmpty X],
          (∃ M : _root_.Specs.UniversalAlgebra.LawvereTheory.model L, Carrier M = X) ↔ IsEmpty (L.Hom 0 1))

end UniversalAlgebra.PresentedTheoryModelsSpec
