import Mathlib.Topology.Category.Locale

/-! Shared definitions for FND07-D02-01 through FND07-D02-03.
Use Order.Frame and FrameHom throughout. The latter preserves sSup on
all sets (including ∅), binary infima and top (the empty infimum).
Locale is Mathlib's opposite category of bundled frames. -/

open CategoryTheory

universe u

namespace Specs.JointFoundations.FND07.Frames

def implicationType := ∀ {L : Type u} [Order.Frame L], L → L → L

noncomputable def implication {L : Type u} [Order.Frame L] (a b : L) : L :=
  sSup {c : L | a ⊓ c ≤ b}

def PointType := ∀ (L : Type u) [Order.Frame L], Type u

/-- False and True are the two values of the truth frame. -/
abbrev Point (L : Type u) [Order.Frame L] := FrameHom L Prop

def sigmaType := ∀ {L : Type u} [Order.Frame L], L → Set (Point L)

def sigma {L : Type u} [Order.Frame L] (a : L) : Set (Point L) :=
  {p | p a}

def SpatialType := ∀ (L : Type u) [Order.Frame L], Prop

def Spatial (L : Type u) [Order.Frame L] : Prop :=
  Function.Injective (sigma (L := L))

def omegaType := TopCat.{u} ⥤ Locale.{u}

/-- Sends X to the locale of TopologicalSpace.Opens X. -/
noncomputable def omega : TopCat.{u} ⥤ Locale.{u} := topToLocale

def truthCasesType : Prop := ∀ p : Prop, p = ⊥ ∨ p = ⊤

end Specs.JointFoundations.FND07.Frames
