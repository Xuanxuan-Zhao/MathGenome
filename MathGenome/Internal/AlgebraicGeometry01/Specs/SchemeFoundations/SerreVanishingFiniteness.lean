import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistSheaves

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SerreVanishingFiniteness

open CoherentModules (IsCoherent)
open DerivedSchemeSections (baseCohomologyValue)
open ProjectiveTwistSheaves (embeddedTwist)
open RelativeProjectiveSpace (projectiveSpace)
open _root_.SchemeFoundations.LineBundleSpecs (GloballyGenerated)

/-- The cohomology of a coherent sheaf on a closed subscheme of projective
space is finite over the coefficient ring, via the structure morphism. -/
def FinitenessStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (n : ℕ) {X : Scheme.{u}}
    (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (F : X.Modules), IsCoherent F → ∀ q : ℕ,
      Module.Finite A ((baseCohomologyValue (i ≫ (projectiveSpace (Spec A) n).hom) ⊤ q).obj F)

/-- One bound gives both generation by global sections and vanishing in
every positive cohomological degree for all larger integral twists. -/
def VanishingAndGenerationStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (n : ℕ) {X : Scheme.{u}}
    (i : X ⟶ (projectiveSpace (Spec A) n).left) [IsClosedImmersion i]
    (F : X.Modules), IsCoherent F → ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d →
      GloballyGenerated (embeddedTwist i F d) ∧
        ∀ q : ℕ, 0 < q →
          Limits.IsZero
            ((baseCohomologyValue (i ≫ (projectiveSpace (Spec A) n).hom) ⊤ q).obj
              (embeddedTwist i F d))

end Specs.SchemeFoundations.SerreVanishingFiniteness
