import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Cubic

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace Specs.JointGeometry.ShortWeierstrass.Translation

attribute [local instance] Classical.decEq

/-- On the nonsingular projective short Weierstrass cubic, chord-and-tangent
translation by a point is a regular automorphism over the base. Its inverse
realizes translation by the opposite point, including at infinity. -/
def RegularTranslation : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], 3 < ringChar k →
    ∀ (E : Data k) (T : Point E k),
      ∃ t : scheme E ≅ scheme E,
        t.hom ≫ structureMap E = structureMap E ∧
        (∀ P : Point E k, specPoint P ≫ t.hom = specPoint (E := E) (L := k) (P + T)) ∧
        (∀ P : Point E k, specPoint P ≫ t.inv = specPoint (E := E) (L := k) (P + -T))

end Specs.JointGeometry.ShortWeierstrass.Translation
