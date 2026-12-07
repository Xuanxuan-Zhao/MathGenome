import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ProjectiveIdealGenerators

open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)

/-- A finite system of generators for the ideal on a downward closed affine
cover, with the same change-of-frame unit for all generators on an inclusion. -/
def LocalGeneratorsStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (N : ℕ) {X : Scheme.{u}}
    [IsLocallyNoetherian X] (i : X ⟶ (projectiveSpace (Spec A) N).left)
    [IsClosedImmersion i] (I : X.IdealSheafData),
    ∃ (n : ℕ) (F : X.affineOpens → Prop)
      (s : (U : {U : X.affineOpens // F U}) → Fin (n + 1) → I.ideal U.1),
      (∀ x : X, ∃ U : X.affineOpens, F U ∧ x ∈ U.1) ∧
      (∀ {U V : X.affineOpens}, V ≤ U → F U → F V) ∧
      (∀ U : {U : X.affineOpens // F U},
        Ideal.span (Set.range fun j => (s U j).val) = I.ideal U.1) ∧
      (∀ {U V : {U : X.affineOpens // F U}} (h : V ≤ U),
        ∃ z : Γ(X, V.1.1)ˣ, ∀ j,
          (s V j).val = z.val * X.presheaf.map (homOfLE h).op (s U j).val)

end Specs.SchemeFoundations.ProjectiveIdealGenerators
