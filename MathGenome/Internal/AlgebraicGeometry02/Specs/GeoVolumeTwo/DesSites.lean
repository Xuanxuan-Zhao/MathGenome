import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! Chapter 12. The same descent constructions work on Scheme and Over S.
The pullback choices can be arbitrary, including for repeated indices. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor.DescentData'
universe u v w z t
noncomputable section

namespace GeoVolumeTwo.Descent

abbrev fpqcPrecoverage := Scheme.fpqcPrecoverage.{u}
abbrev fppfPrecoverage := Scheme.fppfPrecoverage.{u}
abbrev fpqcTopology := Scheme.fpqcTopology.{u}
abbrev fppfTopology := Scheme.fppfTopology.{u}
abbrev fpqcPrecoverageOver (S : Scheme.{u}) := fpqcPrecoverage.over S
abbrev fppfPrecoverageOver (S : Scheme.{u}) := fppfPrecoverage.over S
abbrev fpqcTopologyOver (S : Scheme.{u}) := fpqcTopology.over S
abbrev fppfTopologyOver (S : Scheme.{u}) := fppfTopology.over S

variable {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-- The category with all compatible families of morphisms.
Mathlib supplies IsIso for every overlap map. -/
abbrev Data := F.DescentData' sq tr

def restriction : F.obj (.mk (op S)) ⥤ Data F sq tr :=
  F.toDescentData f ⋙ fromDescentDataFunctor F sq tr

def Effective : Prop := (restriction F sq tr).IsEquivalence

end GeoVolumeTwo.Descent

namespace Specs.GeoVolumeTwo.DesSites

def precoverageType := Precoverage Scheme.{u}
def topologyType := GrothendieckTopology Scheme.{u}
def precoverageOverType := ∀ S : Scheme.{u}, Precoverage (Over S)
def topologyOverType := ∀ S : Scheme.{u}, GrothendieckTopology (Over S)

def dataType := ∀ {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
  Type (max t w z)

def restrictionType := ∀ {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
  F.obj (.mk (op S)) ⥤ F.DescentData' sq tr

def effectiveType := ∀ {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)),
  Prop

/-- The raw comparison maps are assumed invertible and satisfy only the
triple equation. No self condition is imposed. -/
def diagonal : Prop := ∀ {C : Type u} [Category.{v} C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w,z})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
  (obj : ∀ i, F.obj (.mk (op (X i))))
  (θ : ∀ i j, (F.map (sq i j).p₁.op.toLoc).toFunctor.obj (obj i) ⟶
    (F.map (sq i j).p₂.op.toLoc).toFunctor.obj (obj j)),
  (∀ i j, IsIso (θ i j)) →
  (∀ i j k, pullHom' θ (tr i j k).p (tr i j k).p₁ (tr i j k).p₂ ≫
    pullHom' θ (tr i j k).p (tr i j k).p₂ (tr i j k).p₃ =
    pullHom' θ (tr i j k).p (tr i j k).p₁ (tr i j k).p₃) →
  ∀ i, pullHom' θ (f i) (𝟙 (X i)) (𝟙 (X i)) = 𝟙 _

end Specs.GeoVolumeTwo.DesSites
