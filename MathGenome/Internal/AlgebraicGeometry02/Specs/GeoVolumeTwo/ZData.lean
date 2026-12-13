import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.DerivedSchemeSections
universe u
noncomputable section

namespace GeoVolumeTwo

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}}

/-- Derived evaluation on a Zariski open, over its own ring of functions. -/
abbrev cohomology (U : X.Opens) (i : ℕ) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  cohomologyValue U i

/-- The same functor with scalars restricted along A → Γ(X,U) induced by p. -/
abbrev baseCohomology (p : X ⟶ Spec A) (U : X.Opens) (i : ℕ) :
    X.Modules ⥤ ModuleCat.{u} A :=
  baseCohomologyValue p U i

/-- The derived pushforward takes values in Zariski modules over O_Y. -/
abbrev higherDirectImage (f : X ⟶ Y) (i : ℕ) : X.Modules ⥤ Y.Modules :=
  higherDirectImageValue f i

variable {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules)

/-- As in Volume I's genus convention, use finrank for finite-dimensional Hⁱ. -/
def cohomologyDimension (i : ℕ) : ℕ :=
  Module.finrank k ((baseCohomology p ⊤ i).obj F)

def HasFiniteCohomology : Prop :=
  (∀ i : ℕ, Module.Finite k ((baseCohomology p ⊤ i).obj F)) ∧
  ∃ N : ℕ, ∀ i ≥ N, Subsingleton ((baseCohomology p ⊤ i).obj F)

/-- The high-degree vanishing makes the alternating sum finitely supported. -/
def eulerCharacteristic (_h : HasFiniteCohomology p F) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (cohomologyDimension p F i : ℤ)

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.ZData
open _root_.GeoVolumeTwo

def cohomologyType := ∀ {X : Scheme.{u}} (U : X.Opens) (_ : ℕ),
  X.Modules ⥤ ModuleCat.{u} Γ(X, U)
def baseCohomologyType := ∀ {A : CommRingCat.{u}} {X : Scheme.{u}},
  (X ⟶ Spec A) → X.Opens → ℕ → X.Modules ⥤ ModuleCat.{u} A
def higherDirectImageType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → ℕ → X.Modules ⥤ Y.Modules
def cohomologyDimensionType := ∀ {X : Scheme.{u}} {k : Type u} [Field k],
  (X ⟶ Spec (CommRingCat.of k)) → X.Modules → ℕ → ℕ
def HasFiniteCohomologyType := ∀ {X : Scheme.{u}} {k : Type u} [Field k],
  (X ⟶ Spec (CommRingCat.of k)) → X.Modules → Prop
def eulerCharacteristicType := ∀ {X : Scheme.{u}} {k : Type u} [Field k]
  (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules), HasFiniteCohomology p F → ℤ

end Specs.GeoVolumeTwo.ZData
