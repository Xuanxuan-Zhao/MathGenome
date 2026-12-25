import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry.ProjectiveRichnessSpec

universe u v

def pointOutsideTwoLines : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (l m : P.Line),
    ∃ p : P.Point, ¬ P.Incident p l ∧ ¬ P.Incident p m

def lineAvoidingPoint : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (p : P.Point),
    ∃ l : P.Line, ¬ P.Incident p l

/-- The pencil map takes a line through the point to its intersection with the avoiding line. -/
def pencilEquivalence : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (p : P.Point) (l : P.Line), ¬ P.Incident p l →
    ∃ e : {m : P.Line // P.Incident p m} ≃ {x : P.Point // P.Incident x l},
      ∀ m, P.Incident (e m).val m.val

/-- Projection from an outside center takes a point to the intersection
of its joining line with the target line. -/
def perspectivityFromCenter : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (l m : P.Line) (p : P.Point)
      (hl : ¬ P.Incident p l), ¬ P.Incident p m →
    ∃ e : {x : P.Point // P.Incident x l} ≃ {y : P.Point // P.Incident y m},
      ∀ x, P.Incident (e x).val (P.join (show p ≠ x.val from
        fun h => hl (h.symm ▸ x.property)))

def perspectivity : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (l m : P.Line),
    ∃ (p : P.Point) (hl : ¬ P.Incident p l), ¬ P.Incident p m ∧
      ∃ e : {x : P.Point // P.Incident x l} ≃ {y : P.Point // P.Incident y m},
        ∀ x, P.Incident (e x).val (P.join (show p ≠ x.val from
          fun h => hl (h.symm ▸ x.property)))

def threePointsOnLine : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (l : P.Line),
    ∃ a b c : P.Point, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      P.Incident a l ∧ P.Incident b l ∧ P.Incident c l

def threeLinesThroughPoint : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) (p : P.Point),
    ∃ l m n : P.Line, l ≠ m ∧ l ≠ n ∧ m ≠ n ∧
      P.Incident p l ∧ P.Incident p m ∧ P.Incident p n

end JointGeometry.ProjectiveRichnessSpec
