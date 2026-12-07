import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.ProperCohomologyFiniteness

open CoherentModules (IsCoherent)
open DerivedSchemeSections (baseCohomologyValue higherDirectImageValue)

/-- Over a locally Noetherian base, all higher direct images of a coherent
module under a proper morphism are coherent. -/
def coherentHigherDirectImageType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (F : X.Modules), IsCoherent F →
    ∀ q : ℕ, IsCoherent ((higherDirectImageValue f q).obj F)

/-- On an affine Noetherian base, the cohomology modules are finite and
their associated sheaves identify with the higher direct images. -/
def affineFinitenessType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (F : X.Modules), IsCoherent F →
    ∀ q : ℕ,
      Module.Finite A ((baseCohomologyValue f ⊤ q).obj F) ∧
        Nonempty (AlgebraicGeometry.tilde ((baseCohomologyValue f ⊤ q).obj F) ≅
          (higherDirectImageValue f q).obj F)

end Specs.SchemeFoundations.ProperCohomologyFiniteness
