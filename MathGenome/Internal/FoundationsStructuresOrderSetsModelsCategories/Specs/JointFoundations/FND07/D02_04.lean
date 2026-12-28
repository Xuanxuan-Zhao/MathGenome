import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FrameQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OpenClosedLocales

open CategoryTheory
universe u v

namespace JointFoundations.FND07.Specs

def quotientLocaleMono : Prop :=
  ∀ {L M : Type u} [Order.Frame L] [Order.Frame M] (q : FrameHom L M),
    Function.Surjective q → Mono ((Frm.ofHom q).op : Locale.of M ⟶ Locale.of L)

def sublocaleFactorization : Prop :=
  ∀ {L : Type u} [Order.Frame L] (j k : Nucleus L),
    j ≤ k ↔ ∃! p : FrameHom (Set.range j) (Set.range k),
      Function.Surjective p ∧ p.comp j.restrict = k.restrict

open _root_.Specs.JointFoundations.FND07.Frames in
def nucleiAndSublocales : Prop :=
  nucleusCharacterization.{u} ∧ nucleusFixed.{u} ∧
  fixedFrameInf.{u} ∧ fixedFrameSup.{u} ∧ nucleusProjection.{u} ∧
  frameQuotient.{u,v} ∧ quotientLocaleMono.{u} ∧
  nucleusOrder.{u} ∧ nucleusFactor.{u} ∧ sublocaleFactorization.{u} ∧
  openSublocale.{u} ∧ closedSublocale.{u} ∧ openSubspace.{u} ∧ closedSubspace.{u}

end JointFoundations.FND07.Specs
