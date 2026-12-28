import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InfinityOperads
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A02

open CategoryTheory SSet
noncomputable section
namespace Specs.JointFoundations.FND08.Operadic
universe v u

def innerOverNerveType : Prop :=
  ∀ (A : Type u) [Category.{v} A] {X : SSet.{max u v}},
    Quasicategory X → ∀ p : X ⟶ Nerve A, IsInnerFibration p

def CoherentAlgebras {P V : SSet.{u}} (p : P ⟶ Base) (q : V ⟶ Base) :=
  InertFun p q

def CoherentAlgebrasType := InertFunType.{u}

def funOverQuasicategoryType : Prop :=
  ∀ {P V : SSet.{u}} (p : P ⟶ Base) (q : V ⟶ Base),
    SymmetricMonoidal q → Quasicategory (FunOver p q)

def coherentAlgebrasQuasicategoryType : Prop :=
  ∀ {P V : SSet.{u}} (p : P ⟶ Base) (q : V ⟶ Base),
    SymmetricMonoidal q → Quasicategory (CoherentAlgebras p q)

end Specs.JointFoundations.FND08.Operadic
