import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_AffineDirections

namespace JointGeometry.CompletionSpec

universe u v

def incidenceType :=
  (A : AffinePlane.{u, v}) → IncidenceStructure.{max u v, v}

/-- The two point summands are ordinary points and directions. The extra line
is `none`, and `some l` extends the old line `l` by its direction. -/
def incidenceValue : incidenceType.{u, v} := fun A =>
  { Point := A.Point ⊕ A.Direction
    Line := Option A.Line
    Incident := fun p l =>
      match p, l with
      | .inl a, .some m => A.Incident a m
      | .inr d, .some m => A.direction m = d
      | .inl _, .none => False
      | .inr _, .none => True }

def uniqueJoins : Prop :=
  ∀ A : AffinePlane.{u, v}, (incidenceValue A).HasUniqueJoins

def uniqueMeets : Prop :=
  ∀ A : AffinePlane.{u, v}, (incidenceValue A).HasUniqueMeets

def ordinaryQuadrangle : Prop :=
  ∀ A : AffinePlane.{u, v}, ∃ a b c d : A.Point,
    (incidenceValue A).Quadrangle (.inl a) (.inl b) (.inl c) (.inl d)

end JointGeometry.CompletionSpec
