import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbFunctor
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveMorphisms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Hilb
universe u

namespace Specs.GeoVolumeTwo.HilbClosed

/-- The test map out of F after base change is written with target Y.
Lifting it to E is equivalent by pullback to lifting to the base changed E. -/
def factorization : Prop :=
  ∀ {T F Y E : Scheme.{u}} (p : F ⟶ T) [IsFinite p] [Flat p]
    [LocallyOfFinitePresentation p] (a : F ⟶ Y) (i : E ⟶ Y) [IsClosedImmersion i],
    ∃ J : T.IdealSheafData, ∀ {U : Scheme.{u}} (g : U ⟶ T),
      (∃ b : U ⟶ J.subscheme, b ≫ J.subschemeι = g) ↔
        ∃ c : pullback p g ⟶ E, c ≫ i = pullback.fst p g ≫ a

def presentation : Prop :=
  ∀ {k : Type u} [Field k] (X T : _root_.GeoVolumeTwo.SchemeOverRing k),
    Specs.SchemeFoundations.ClassicalProjectiveMorphisms.ClassicallyProjective X.hom →
    ∀ {E : Scheme.{u}} (i : E ⟶ space X T) [IsClosedImmersion i]
      [IsFinite (i ≫ proj X T)] [Flat (i ≫ proj X T)]
      [LocallyOfFinitePresentation (i ≫ proj X T)],
      LocallyOfFinitePresentation i ∧ QuasiCompact i ∧ QuasiSeparated i

def equality : Prop :=
  ∀ {B : Scheme.{u}} (X T : Over B) (I J : (space X T).IdealSheafData),
    IsFinite (I.subschemeι ≫ proj X T) → Flat (I.subschemeι ≫ proj X T) →
    LocallyOfFinitePresentation (I.subschemeι ≫ proj X T) →
    IsFinite (J.subschemeι ≫ proj X T) → Flat (J.subschemeι ≫ proj X T) →
    LocallyOfFinitePresentation (J.subschemeι ≫ proj X T) →
    ∃ L : T.left.IdealSheafData, ∀ {U : Over B} (f : U ⟶ T),
      (∃ b : U.left ⟶ L.subscheme, b ≫ L.subschemeι = f.left) ↔
        inverseIdeal X f I = inverseIdeal X f J

end Specs.GeoVolumeTwo.HilbClosed
