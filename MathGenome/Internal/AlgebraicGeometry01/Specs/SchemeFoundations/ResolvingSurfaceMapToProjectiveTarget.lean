import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme)
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals (PointBlowupSequence)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)

/-- A map from a dense open of an integral regular Noetherian surface to a
closed subscheme of relative projective space extends after finitely many
closed-point blowups over the complement of that open. -/
def ResolutionStatement : Prop :=
  ∀ (S X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    (x : X ⟶ S), IsRegularScheme X → topologicalKrullDim X = 2 →
  ∀ (N : ℕ) (Y : Scheme.{u}) (i : Y ⟶ (projectiveSpace S N).left)
    [IsClosedImmersion i] (U : X.Opens), Dense (U : Set X) →
  ∀ (g : U.toScheme ⟶ Y),
    g ≫ i ≫ (projectiveSpace S N).hom = U.ι ≫ x →
    ∃ (W : Scheme.{u}) (f : W ⟶ X) (n : ℕ) (h : W ⟶ Y),
      PointBlowupSequence X (U : Set X)ᶜ W f n ∧
        IsIso (pullback.snd f U.ι) ∧
        h ≫ i ≫ (projectiveSpace S N).hom = f ≫ x ∧
        pullback.fst f U.ι ≫ h = pullback.snd f U.ι ≫ g

end Specs.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
