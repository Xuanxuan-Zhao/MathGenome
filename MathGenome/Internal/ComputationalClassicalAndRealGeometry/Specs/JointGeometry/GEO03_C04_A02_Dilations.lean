import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Overlap

namespace JointGeometry.PencilDilationSpec

universe u v

variable (P : ProjectivePlane.{u, v}) (H : P.Line)

local notation "D" => P.toIncidenceStructure.deleteLine H

def ThreePointsPerLine : Prop :=
  ∀ s : (D).Line, ∃ a b c : (D).Point, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (D).Incident a s ∧ (D).Incident b s ∧ (D).Incident c s

/-- A dilation sending one ordinary point to another on its pencil line.
It preserves each pencil line, moves all ordinary points away from the
center, and fixes the center when it is ordinary. In particular, an ideal
center gives a fixed-point-free dilation. -/
def existsDilationAt : Prop :=
    ConfigurationSpec.desarguesianValue P → ThreePointsPerLine P H →
    ∀ (J : P.Point) (l : DilationSpec.pencilLineValue P H J) (U U' : (D).Point),
      DilationSpec.pencilPointValue P H J l U →
      DilationSpec.pencilPointValue P H J l U' → U ≠ U' →
      ∃ f : (D).Point ≃ (D).Point,
        (∀ X Y : (D).Point, X ≠ Y → OverlapSpec.ParallelJoins P H X Y (f X) (f Y)) ∧
        f U = U' ∧
        (∀ (m : DilationSpec.pencilLineValue P H J) (X : (D).Point),
          (D).Incident (f X) m.val ↔ (D).Incident X m.val) ∧
        (∀ X : (D).Point, X.val ≠ J → X ≠ f X) ∧
        (∀ X : (D).Point, X.val = J → f X = X)

def existsDilation : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line), existsDilationAt P H

end JointGeometry.PencilDilationSpec
