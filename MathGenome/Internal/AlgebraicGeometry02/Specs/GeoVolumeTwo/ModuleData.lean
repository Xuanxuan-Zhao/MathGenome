import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeFlatLocus
import Mathlib.AlgebraicGeometry.Modules.Tilde

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section

namespace GeoVolumeTwo

abbrev ModuleSheaf (X : Scheme.{u}) := X.Modules
abbrev associatedSheaf (A : CommRingCat.{u}) : ModuleCat.{u} A ⥤ (Spec A).Modules :=
  tilde.functor A

variable {X Y S T : Scheme.{u}}

abbrev IsQuasicoherent (M : X.Modules) : Prop := M.IsQuasicoherent
abbrev IsCoherent (M : X.Modules) : Prop :=
  Specs.SchemeFoundations.CoherentModules.IsCoherent M
abbrev IsFiniteLocallyFree (M : X.Modules) : Prop :=
  SchemeFoundations.LineBundleSpecs.IsFiniteLocallyFree M

/-- A single rank on all neighbourhoods in the trivializing cover.
For d = 0 the free module is an empty coproduct. -/
def IsLocallyFreeOfRank (M : X.Modules) (d : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (M.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin d)))

/-- Restrict scalars on each module stalk along the local ring map of f. -/
def IsRelativelyFlat (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∀ x : X, Specs.SchemeFoundations.RelativeFlatLocus.flatAt f M x

abbrev modulePullback (f : X ⟶ Y) : Y.Modules ⥤ X.Modules :=
  Scheme.Modules.pullback f

abbrev moduleBaseChange (Z : Over S) (g : T ⟶ S) :
    Z.left.Modules ⥤ ((baseChange g).obj Z).left.Modules :=
  modulePullback (projection Z g)

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.ModuleData
open _root_.GeoVolumeTwo

def ModuleSheafType := Scheme.{u} → Type (u+1)
def associatedSheafType := ∀ A : CommRingCat.{u}, ModuleCat.{u} A ⥤ (Spec A).Modules
def modulePredicateType := ∀ {X : Scheme.{u}}, X.Modules → Prop
def IsLocallyFreeOfRankType := ∀ {X : Scheme.{u}}, X.Modules → ℕ → Prop
def IsRelativelyFlatType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → X.Modules → Prop
def modulePullbackType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Y.Modules ⥤ X.Modules
def moduleBaseChangeType := ∀ {S T : Scheme.{u}} (Z : Over S) (g : T ⟶ S),
  Z.left.Modules ⥤ ((baseChange g).obj Z).left.Modules

end Specs.GeoVolumeTwo.ModuleData
