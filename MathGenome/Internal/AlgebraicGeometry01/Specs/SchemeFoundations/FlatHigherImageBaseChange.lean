import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! Quasi-coherence and flat base change for higher direct images of
quasi-coherent modules under quasi-compact, quasi-separated morphisms. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)

universe u

namespace Specs.SchemeFoundations.FlatHigherImageBaseChange

def quasiCoherentType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (F : X.Modules), F.IsQuasicoherent → ∀ q : ℕ,
    ((higherDirectImageValue f q).obj F).IsQuasicoherent

def flatBaseChangeType : Prop :=
  ∀ {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) [QuasiCompact f] [QuasiSeparated f] [Flat g]
    (F : X.Modules), F.IsQuasicoherent → ∀ q : ℕ,
    IsIso (comparisonValueOnSquare h q F)

end Specs.SchemeFoundations.FlatHigherImageBaseChange
