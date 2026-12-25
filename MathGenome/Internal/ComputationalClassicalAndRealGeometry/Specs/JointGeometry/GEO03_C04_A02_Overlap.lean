import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_A02_Pencil

namespace JointGeometry.OverlapSpec

universe u v

variable (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point)

local notation "A" => P.toIncidenceStructure.deleteLine H
local notation "L" => DilationSpec.pencilLineValue P H J
local notation "On" => DilationSpec.pencilPointValue P H J

/-- The two pairs of points lie on parallel sides in the deletion.
In the construction each pair lies on distinct pencil lines, so
each side is the unique affine join of its endpoints. -/
def ParallelJoins (U X U' X' : (A).Point) : Prop :=
  ∃ s t : (A).Line, PencilSpec.IsSide U X s ∧ PencilSpec.IsSide U' X' t ∧ (A).Parallel s t

/-- The defining intersection for the move from base point U to U'. -/
def IsImage (m : L) (U U' X X' : (A).Point) : Prop :=
  (A).Incident X' m.val ∧ ParallelJoins P H U X U' X'

/-- The intersection is unique, moves X, and stays away from the center. -/
def intersectionAt : Prop :=
  ∀ (l m : L) (U U' X : (A).Point),
    l ≠ m → On l U → On l U' → U ≠ U' → On m X →
    (∃! X', IsImage P H J m U U' X X') ∧
    ∀ X', IsImage P H J m U U' X X' → X ≠ X' ∧ On m X'

/-- Changing the base to B and its image sends U to U' and agrees
with the original construction on all lines distinct from both base lines. -/
def rebaseAt : Prop :=
  ConfigurationSpec.desarguesianValue P →
  ∀ (l m : L) (U U' B B' : (A).Point),
    l ≠ m → On l U → On l U' → U ≠ U' → On m B →
    IsImage P H J m U U' B B' →
    IsImage P H J l B B' U U' ∧
    ∀ (n : L) (X X' : (A).Point), l ≠ n → m ≠ n → On n X →
      IsImage P H J n U U' X X' → IsImage P H J n B B' X X'

/-- On the original base line, the intersection using B and its image
is independent of B, including when B and C lie on the same pencil line. -/
def independentAt : Prop :=
  ConfigurationSpec.desarguesianValue P →
  (∀ s : (A).Line, ∃ a b c : (A).Point, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (A).Incident a s ∧ (A).Incident b s ∧ (A).Incident c s) →
  ∀ (l m n : L) (U U' B B' C C' X Y Z : (A).Point),
    l ≠ m → l ≠ n → On l U → On l U' → U ≠ U' → On l X → On m B → On n C →
    IsImage P H J m U U' B B' → IsImage P H J n U U' C C' →
    IsImage P H J l B B' X Y → IsImage P H J l C C' X Z → Y = Z

def intersection : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point), intersectionAt P H J

def rebase : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point), rebaseAt P H J

def independent : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (H : P.Line) (J : P.Point), independentAt P H J

end JointGeometry.OverlapSpec
