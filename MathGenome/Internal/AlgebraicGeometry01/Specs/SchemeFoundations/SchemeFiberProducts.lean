import Mathlib.AlgebraicGeometry.Pullbacks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.SchemeFiberProducts

/-- Pairs of maps from a test scheme that agree over the base scheme. -/
abbrev CompatibleMaps {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (T : Scheme.{u}) :=
  { p : (T ⟶ X) × (T ⟶ Y) // p.1 ≫ f = p.2 ≫ g }

/-- Precomposition on compatible pairs of maps. -/
def CompatibleMaps.precomp {X Y S T T' : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (a : T' ⟶ T) (p : CompatibleMaps f g T) : CompatibleMaps f g T' :=
  ⟨(a ≫ p.val.1, a ≫ p.val.2), by
    simpa only [Category.assoc] using congrArg (fun k : T ⟶ S => a ≫ k) p.property⟩

end SchemeFoundations.SchemeFiberProducts

namespace Specs.SchemeFoundations.SchemeFiberProducts

open _root_.SchemeFoundations.SchemeFiberProducts

noncomputable section

def fiberProductType :=
  ∀ {X Y S : Scheme.{u}}, (X ⟶ S) → (Y ⟶ S) → Scheme.{u}

def fiberProductValue : fiberProductType :=
  fun f g => pullback f g

def fstType :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S), fiberProductValue f g ⟶ X

def fstValue : fstType :=
  fun f g => pullback.fst f g

def sndType :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S), fiberProductValue f g ⟶ Y

def sndValue : sndType :=
  fun f g => pullback.snd f g

def conditionType : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S), fstValue f g ≫ f = sndValue f g ≫ g

def homEquivType :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.{u}),
    (T ⟶ fiberProductValue f g) ≃ CompatibleMaps f g T

def homEquivValue : homEquivType :=
  fun {X Y S} f g T =>
    show (T ⟶ pullback f g) ≃ CompatibleMaps f g T from
      { toFun := fun h => ⟨(h ≫ pullback.fst f g, h ≫ pullback.snd f g), by
          rw [Category.assoc, Category.assoc, pullback.condition]⟩
        invFun := fun p => pullback.lift p.val.1 p.val.2 p.property
        left_inv := fun _ => pullback.hom_ext (pullback.lift_fst ..) (pullback.lift_snd ..)
        right_inv := fun _ => Subtype.ext (Prod.ext (pullback.lift_fst ..) (pullback.lift_snd ..)) }

def homEquivNaturalType : Prop :=
  ∀ {X Y S T T' : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (a : T' ⟶ T) (h : T ⟶ fiberProductValue f g),
    homEquivValue f g T' (a ≫ h) = CompatibleMaps.precomp a (homEquivValue f g T h)

end

end Specs.SchemeFoundations.SchemeFiberProducts
