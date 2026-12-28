import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BiQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_01

namespace JointFoundations.FND07.C05_02
open C05_01 QuotientAddGroup
universe u v

def ConvexSubgroup {G : Type u} [AddCommGroup G] (r : G → G → Prop) (H : AddSubgroup G) : Prop :=
  ∀ a x b, a ∈ H → b ∈ H → r a x → r x b → x ∈ H

def imageCone {G : Type u} [AddCommGroup G] (r : G → G → Prop) (H : AddSubgroup G) :
    Set (G ⧸ H) := mk' H '' cone r

namespace Specs

def quotientCone : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (r : G → G → Prop) (H : AddSubgroup G),
    TranslationOrder r → ConvexSubgroup r H → AddCone (imageCone r H)

def quotientOrder : Prop :=
  ∀ {G : Type u} [AddCommGroup G] (r : G → G → Prop) (H : AddSubgroup G),
    TranslationOrder r → (∀ x y, r x y ∨ r y x) → ConvexSubgroup r H →
    let t := rel (imageCone r H)
    TranslationOrder t ∧ cone t = imageCone r H ∧ (∀ x y, t x y ∨ t y x) ∧
    (∀ x y, r x y → t (mk' H x) (mk' H y)) ∧
    ∀ s : G ⧸ H → G ⧸ H → Prop, TranslationOrder s →
      (∀ x y, r x y → s (mk' H x) (mk' H y)) → s = t

def factor : Prop :=
  ∀ {G : Type u} {K : Type v} [AddCommGroup G] [AddGroup K]
    (r : G → G → Prop) (H : AddSubgroup G) (s : K → K → Prop)
    (f : G →+ K) (hf : H ≤ f.ker), TranslationOrder r → (∀ x y, r x y → s (f x) (f y)) →
    (∀ x y, rel (imageCone r H) x y → s (lift H f hf x) (lift H f hf y)) ∧
    (lift H f hf).comp (mk' H) = f ∧
    ∀ g : G ⧸ H →+ K, g.comp (mk' H) = f → g = lift H f hf

def kernelConvex : Prop :=
  ∀ {G : Type u} {K : Type v} [AddCommGroup G] [AddGroup K]
    (r : G → G → Prop) (s : K → K → Prop) (f : G →+ K),
    (∀ x y, s x y → s y x → x = y) → (∀ x y, r x y → s (f x) (f y)) →
    ConvexSubgroup r f.ker

def mulQuotientCone : Prop := BiQuotient.Specs.quotientCone.{u}
def mulQuotientOrder : Prop := BiQuotient.Specs.quotientOrder.{u}
def mulFactor : Prop := BiQuotient.Specs.factor.{u,v}
def mulKernelConvex : Prop := BiQuotient.Specs.kernelConvex.{u,v}

end Specs
end JointFoundations.FND07.C05_02
