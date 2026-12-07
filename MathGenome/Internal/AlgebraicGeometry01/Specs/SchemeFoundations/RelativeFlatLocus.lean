import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.RelativeFlatLocus

open Specs.SchemeFoundations.CoherentModules (IsCoherent)

noncomputable abbrev stalkModule {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk
    (show PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) from F.val).presheaf x))

/-- Flatness of the actual module stalk after restricting scalars along the
local-ring map of the morphism. -/
def flatAt {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X) : Prop :=
  letI := stalkModule F x
  letI : Module (S.presheaf.stalk (f x)) (F.presheaf.stalk x) :=
    Module.compHom _ (f.stalkMap x).hom
  Module.Flat (S.presheaf.stalk (f x)) (F.presheaf.stalk x)

/-- The relative flat locus of any coherent module is open. -/
def moduleFlatLocus : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsLocallyNoetherian S]
    (F : X.Modules), IsCoherent F → IsOpen {x : X | flatAt f F x}

/-- The locus where the local-ring map of the morphism is flat is open. -/
def morphismFlatLocus : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [IsLocallyNoetherian S],
    IsOpen {x : X | RingHom.Flat (f.stalkMap x).hom}

end Specs.SchemeFoundations.RelativeFlatLocus
