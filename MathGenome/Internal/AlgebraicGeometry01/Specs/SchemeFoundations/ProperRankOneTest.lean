import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.ProperRankOneTest

open CoherentModules (IsCoherent)
open DerivedSchemeSections (baseCohomologyValue)
open _root_.SchemeFoundations.LineBundleSpecs (unit)

/-- On an integral scheme, a coherent module of generic rank one is
trivial of rank one on some open neighbourhood of the generic point. -/
def HasGenericRankOne {Z : Scheme.{u}} [IsIntegral Z] (G : Z.Modules) : Prop :=
  ∃ U : Z.Opens, genericPoint Z ∈ U ∧ Nonempty (G.restrict U.ι ≅ unit U.toScheme)

/-- The rank-one test for finiteness of coherent cohomology on a proper scheme. -/
def Statement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] {Z : Scheme.{u}} [IsIntegral Z]
    (f : Z ⟶ Spec A) [IsProper f],
    ∃ G : Z.Modules, IsCoherent G ∧ HasGenericRankOne G ∧
      ∀ q : ℕ, Module.Finite A ((baseCohomologyValue f ⊤ q).obj G)

end Specs.SchemeFoundations.ProperRankOneTest
