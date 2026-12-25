import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Lattice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_AffineDirections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Dilation

namespace JointGeometry.TranslationSpec

universe u v

def allDisplacementsParallel : Prop :=
  ∀ (A : AffinePlane.{u, v}) (t : Equiv.Perm A.Point),
    DilationSpec.translationValue A t →
    ∀ (X Y : A.Point) (hX : X ≠ t X) (hY : Y ≠ t Y),
      A.toIncidenceStructure.Parallel (A.join hX) (A.join hY)

def inverseTranslation : Prop :=
  ∀ (A : AffinePlane.{u, v}) (t : Equiv.Perm A.Point),
    DilationSpec.translationValue A t → DilationSpec.translationValue A t⁻¹

def compositeTranslation : Prop :=
  ∀ (A : AffinePlane.{u, v}) (t s : Equiv.Perm A.Point),
    DilationSpec.translationValue A t → DilationSpec.translationValue A s →
    DilationSpec.translationValue A (t * s)

def fixedPointComposite : Prop :=
  ∀ (A : AffinePlane.{u, v}) (t s : Equiv.Perm A.Point),
    DilationSpec.translationValue A t → DilationSpec.translationValue A s →
    ∀ X : A.Point, (t * s) X = X → t * s = 1

def directionIffPreservesLines : Prop :=
  ∀ (A : AffinePlane.{u, v}) (d : A.Line) (t : Equiv.Perm A.Point),
    DilationSpec.translationValue A t →
    (DilationSpec.directionalTranslationValue A d t ↔
      ∀ l : A.Line, A.toIncidenceStructure.Parallel l d →
        ∀ X : A.Point, A.Incident (t X) l ↔ A.Incident X l)

def regularTranslationGroup : Prop :=
  ∀ (A : AffinePlane.{u, v}),
    (∀ (X Y : A.Point), X ≠ Y →
      ∃ t : Equiv.Perm A.Point, DilationSpec.dilationValue A t ∧
        (∀ Z : A.Point, Z ≠ t Z) ∧ t X = Y) →
    ∃ (T : Subgroup (Equiv.Perm A.Point)) (Td : A.Direction → Subgroup T),
      (∀ t : Equiv.Perm A.Point, t ∈ T ↔ DilationSpec.translationValue A t) ∧
      (∀ X Y : A.Point, ∃! t : T, t • X = Y) ∧
      (∀ (l : A.Line) (t : T), t ∈ Td (A.direction l) ↔
        DilationSpec.directionalTranslationValue A l t.val) ∧
      (∀ d e : A.Direction, d ≠ e → Disjoint (Td d) (Td e))

end JointGeometry.TranslationSpec
