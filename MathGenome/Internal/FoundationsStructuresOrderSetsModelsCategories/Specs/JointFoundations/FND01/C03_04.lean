import Mathlib.Logic.Function.Basic

universe u v

/-- FND01-C03-04, with sets represented by their carrier types. -/
def Specs.JointFoundations.FND01.schroederBernstein : Prop :=
  ∀ {A : Type u} {B : Type v} {f : A → B} {g : B → A},
    Function.Injective f → Function.Injective g → ∃ h : A → B, Function.Bijective h
