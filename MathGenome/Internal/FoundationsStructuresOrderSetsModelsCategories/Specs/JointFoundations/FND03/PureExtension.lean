import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PureEquations
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder Cardinal
namespace JointFoundations.FND03

inductive AddGroupFunc : ℕ → Type
  | zero : AddGroupFunc 0
  | neg : AddGroupFunc 1
  | add : AddGroupFunc 2

def addGroupLanguage : Language where
  Functions := AddGroupFunc
  Relations := fun _ => Empty

instance addGroupStructure (U : Type*) [AddCommGroup U] : addGroupLanguage.Structure U where
  funMap := fun {_} f x => match f with
    | AddGroupFunc.zero => 0
    | AddGroupFunc.neg => -x 0
    | AddGroupFunc.add => x 0 + x 1
  RelMap := fun {_} r => nomatch r

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def pureExtensionType : Prop :=
  ∀ {G U : Type*} [AddCommGroup G] [AddCommGroup U]
    (D : AddSubgroup G), Pure D →
    IsSaturated_value addGroupLanguage U (ℵ_ 1 : Cardinal.{0}) →
    ∀ f : D →+ U, ∃ F : G →+ U, ∀ d : D, F d = f d

end Specs.JointFoundations.FND03
