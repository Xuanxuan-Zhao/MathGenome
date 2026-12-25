import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Regular

namespace JointGeometry.TranslationSpec

universe u v

/-- The permutations belonging to the translation group commute whenever
fixed-point-free dilations can move any point to any distinct point. -/
def abelianTranslationGroup : Prop :=
  ∀ (A : AffinePlane.{u, v}),
    (∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, DilationSpec.dilationValue A t ∧
        (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y) →
    ∀ (t s : Equiv.Perm A.Point),
      DilationSpec.translationValue A t → DilationSpec.translationValue A s →
      t * s = s * t

end JointGeometry.TranslationSpec
