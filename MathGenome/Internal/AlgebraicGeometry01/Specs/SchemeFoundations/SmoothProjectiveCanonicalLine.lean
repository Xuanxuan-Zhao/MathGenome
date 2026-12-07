import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothEmbeddingAdjunction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction (PureDimension projective)

universe u

namespace Specs.SchemeFoundations.SmoothProjectiveCanonicalLine

/-- The top relative differential sheaf is a line bundle on the smooth source. -/
def CanonicalIsLineBundle : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)],
    PureDimension Z d → IsLineBundle (relativeDifferentialForms (i ≫ (projective k n).hom) d)

/-- The same top differential sheaf is quasi-coherent. -/
def CanonicalIsQuasicoherent : Prop :=
  ∀ (k : Type u) [Field k] (n d : ℕ) {Z : Scheme.{u}}
    (i : Z ⟶ (projective k n).left) [IsClosedImmersion i]
    [Smooth (i ≫ (projective k n).hom)],
    PureDimension Z d → (relativeDifferentialForms (i ≫ (projective k n).hom) d).IsQuasicoherent

end Specs.SchemeFoundations.SmoothProjectiveCanonicalLine
