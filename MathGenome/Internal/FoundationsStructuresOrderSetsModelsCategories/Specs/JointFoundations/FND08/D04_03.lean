import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OperatorSegal
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.TensorOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.TupleTest

open CategoryTheory SSet
noncomputable section
namespace Specs.JointFoundations.FND08.D04_03
open _root_.JointFoundations.FND08 SOp Operadic
universe u v w
attribute [local instance] uliftCategory

def AllComparisons {E : SSet.{u}} (p : E ⟶ Base) : Prop :=
  ∀ n : FinStar, ∃ (_ : Quasicategory (fiber p n).toSSet) (_ : Quasicategory (powers p n)),
    ∀ F, IsComparison p n F → CategoricalEquivalence F

def NerveResult (P : SimplicialOperad.{u,u,w}) (R : ∀ {E : SSet.{u}}, (E ⟶ Base) → Prop) : Prop :=
  ∃ C : SimplicialCategory.{u} (Obj P), Realizes P C ∧
    (letI := C
     ∃ p : CoherentNerve (Obj P) ⟶ Base,
       OperatorSegal.labels P p ∧ R p ∧ IsInnerFibration p ∧
       OperatorSegal.coordinates P p ∧ AllComparisons p)

def operadicNerve : Prop :=
  ∀ P : SimplicialOperad.{u,u,w},
    (∀ {I : Type w} [Finite I] (x : I → P.Color) z, IsKanComplex (P.Op x z)) →
    NerveResult P InfinityOperad

def symmetric : Prop :=
  ∀ {E : SSet.{u}} (p : E ⟶ Base), InfinityOperad p →
    ((∀ x n (a : arity p x ⟶ n), HasLift p x a) ↔ SymmetricMonoidal p ∧ IsInnerFibration p)

def tensorNerve : Prop :=
  ∃ d : TensorOperators.Choices.{w},
    ∀ (D : Type u) [Category.{u} D] [MonoidalCategory D] [SymmetricCategory D],
    let T := TensorOperators.tensors d D
    D04.Coherent T ∧ ∃ h : D04.Laws T (id : D → D),
      TensorOperators.Universal T h ∧ NerveResult (discreteSimp (D04.endo T id h)) SymmetricMonoidal

def tuples : Prop := tupleTest.{u} ∧ fiberTupleTest.{u}
def NerveResultMixed (P : SimplicialOperad.{u,v,w}) (R : ∀ {E : SSet.{max u v}}, (E ⟶ Base) → Prop) : Prop :=
  ∃ C : SimplicialCategory.{v} (Obj P), Realizes P C ∧
    (letI := C
     ∃ p : CoherentNerve (Obj P) ⟶ Base,
       OperatorSegal.Large.labels P p ∧ R p ∧ IsInnerFibration p ∧
       OperatorSegal.Large.coordinates P p ∧ AllComparisons p)

def operadicNerveMixed : Prop :=
  ∀ P : SimplicialOperad.{u,v,w},
    (∀ {I : Type w} [Finite I] (x : I → P.Color) z, IsKanComplex (P.Op x z)) →
    NerveResultMixed P InfinityOperad

def tensorNerveMixed : Prop :=
  ∃ d : TensorOperators.Choices.{w},
    ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D],
    let T := TensorOperators.tensors d D
    D04.Coherent T ∧ ∃ h : D04.Laws T (id : D → D),
      TensorOperators.Universal T h ∧ NerveResultMixed (discreteSimp (D04.endo T id h)) SymmetricMonoidal

end Specs.JointFoundations.FND08.D04_03
