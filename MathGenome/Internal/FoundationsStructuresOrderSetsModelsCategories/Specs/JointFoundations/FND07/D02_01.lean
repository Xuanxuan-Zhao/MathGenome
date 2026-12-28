import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Frames

open CategoryTheory TopologicalSpace
universe u v w

namespace Specs.JointFoundations.FND07.Frames

def frameLaw : Prop :=
  ∀ {L : Type u} [Order.Frame L] (a : L) (S : Set L),
    a ⊓ sSup S = sSup ((fun c => a ⊓ c) '' S)

def meetAdjunction : Prop :=
  ∀ {L : Type u} [Order.Frame L] (a : L),
    GaloisConnection (fun c => a ⊓ c) (implication a)

def frameMapLaws : Prop :=
  ∀ {L : Type u} {M : Type v} [Order.Frame L] [Order.Frame M] (f : FrameHom L M),
    (∀ S : Set L, f (sSup S) = sSup (f '' S)) ∧
    (∀ {ι : Type w} (s : Finset ι) (g : ι → L), f (s.inf g) = s.inf (f ∘ g)) ∧
    f ⊥ = ⊥ ∧ f ⊤ = ⊤

def opensBounds : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : Set (Opens X)),
    ((sSup S : Opens X) : Set X) = ⋃ U ∈ S, (U : Set X) ∧
    ((sInf S : Opens X) : Set X) = interior (⋂ U ∈ S, (U : Set X))

def inverseImage : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : Opens Y), (Opens.comap f U : Set X) = f ⁻¹' (U : Set Y)

def omegaAction : Prop :=
  (∀ X : TopCat.{u}, omega.obj X = Locale.of (Opens X)) ∧
  (∀ {X Y : TopCat.{u}} (f : X ⟶ Y), (omega.map f).unop.hom = Opens.comap f.hom) ∧
  (∀ X : TopCat.{u}, omega.map (𝟙 X) = 𝟙 (omega.obj X)) ∧
  (∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    omega.map (f ≫ g) = omega.map f ≫ omega.map g ∧
    Opens.comap (f ≫ g).hom = (Opens.comap f.hom).comp (Opens.comap g.hom))

end Specs.JointFoundations.FND07.Frames
