import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.GroupCones
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace JointFoundations.FND07.BiQuotient
open GroupCones QuotientGroup
universe u v

def ConvexSubgroup {G : Type u} [Group G] (r : G → G → Prop) (H : Subgroup G) : Prop :=
  ∀ a x b, a ∈ H → b ∈ H → r a x → r x b → x ∈ H

def imageCone {G : Type u} [Group G] (r : G → G → Prop) (H : Subgroup G) [H.Normal] :
    Set (G ⧸ H) := mk' H '' cone r

namespace Specs

def quotientCone : Prop :=
  ∀ {G : Type u} [Group G] (r : G → G → Prop) (H : Subgroup G) [H.Normal],
    BiOrder r → ConvexSubgroup r H → IsCone (imageCone r H)

def quotientOrder : Prop :=
  ∀ {G : Type u} [Group G] (r : G → G → Prop) (H : Subgroup G) [H.Normal],
    BiOrder r → (∀ x y, r x y ∨ r y x) → ConvexSubgroup r H →
    let t := rel (imageCone r H)
    BiOrder t ∧ cone t = imageCone r H ∧ (∀ x y, t x y ∨ t y x) ∧
    (∀ x y, r x y → t (mk' H x) (mk' H y)) ∧
    ∀ s : G ⧸ H → G ⧸ H → Prop, BiOrder s →
      (∀ x y, r x y → s (mk' H x) (mk' H y)) → s = t

def factor : Prop :=
  ∀ {G : Type u} {K : Type v} [Group G] [Group K]
    (r : G → G → Prop) (H : Subgroup G) [H.Normal] (s : K → K → Prop)
    (f : G →* K) (hf : H ≤ f.ker), BiOrder r → (∀ x y, r x y → s (f x) (f y)) →
    (∀ x y, rel (imageCone r H) x y → s (lift H f hf x) (lift H f hf y)) ∧
    (lift H f hf).comp (mk' H) = f ∧
    ∀ g : G ⧸ H →* K, g.comp (mk' H) = f → g = lift H f hf

def kernelConvex : Prop :=
  ∀ {G : Type u} {K : Type v} [Group G] [Group K]
    (r : G → G → Prop) (s : K → K → Prop) (f : G →* K),
    (∀ x y, s x y → s y x → x = y) → (∀ x y, r x y → s (f x) (f y)) →
    ConvexSubgroup r f.ker

end Specs
end JointFoundations.FND07.BiQuotient
