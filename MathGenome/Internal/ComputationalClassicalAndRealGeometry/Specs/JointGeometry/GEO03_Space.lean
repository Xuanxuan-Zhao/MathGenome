import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence

namespace JointGeometry

universe u v w u' v'

/-- The three sorts and incidence relations of a spatial incidence structure. -/
structure SpaceIncidence extends IncidenceStructure.{u, v} where
  Plane : Type w
  PointInPlane : Point → Plane → Prop
  LineInPlane : Line → Plane → Prop

/-- Full incidence on the points and lines of a specified plane. -/
def SpaceIncidence.planeIncidence (I : SpaceIncidence.{u, v, w}) (π : I.Plane) :
    IncidenceStructure.{u, v} where
  Point := {p : I.Point // I.PointInPlane p π}
  Line := {l : I.Line // I.LineInPlane l π}
  Incident p l := I.Incident p.val l.val

/-- Incidence axioms for projective three-space. Line and plane types are
abstract, and incidence has no coordinate or finiteness assumption. -/
structure ProjectiveSpace3 extends SpaceIncidence.{u, v, w} where
  unique_join : toIncidenceStructure.HasUniqueJoins
  three_points : ∀ l : Line, ∃ a b c : Point,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Incident a l ∧ Incident b l ∧ Incident c l
  point_in_plane : ∀ {p : Point} {l : Line} {π : Plane},
    Incident p l → LineInPlane l π → PointInPlane p π
  join_in_plane : ∀ {a b : Point} {l : Line} {π : Plane},
    a ≠ b → Incident a l → Incident b l →
    PointInPlane a π → PointInPlane b π → LineInPlane l π
  plane_unique_meet : ∀ π : Plane, (toSpaceIncidence.planeIncidence π).HasUniqueMeets
  plane_quadrangle : ∀ π : Plane, ∃ a b c d : (toSpaceIncidence.planeIncidence π).Point,
    (toSpaceIncidence.planeIncidence π).Quadrangle a b c d
  plane_exists : Nonempty Plane
  unique_plane : ∀ {a b c : Point}, toIncidenceStructure.Triangle a b c →
    ∃! π : Plane, PointInPlane a π ∧ PointInPlane b π ∧ PointInPlane c π
  outside_point : ∀ π : Plane, ∃ p : Point, ¬ PointInPlane p π
  planes_intersect : ∀ {π σ : Plane}, π ≠ σ →
    ∃ l : Line, ∀ p : Point, Incident p l ↔ PointInPlane p π ∧ PointInPlane p σ
  line_meets_plane : ∀ (l : Line) (π : Plane), ∃ p : Point, Incident p l ∧ PointInPlane p π

/-- A plane embedding identifies the given plane with the full induced incidence
on an ambient plane. -/
structure PlaneEmbedding (P : ProjectivePlane.{u', v'}) (S : ProjectiveSpace3.{u, v, w}) where
  plane : S.Plane
  iso : IncidenceIso P.toIncidenceStructure (S.planeIncidence plane)

namespace SpaceSpec
-- The binding signatures name their universe parameters explicitly.
set_option linter.checkUnivs false

def spaceType :=
  (I : SpaceIncidence.{u, v, w}) →
    I.toIncidenceStructure.HasUniqueJoins →
    (∀ l : I.Line, ∃ a b c : I.Point,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ I.Incident a l ∧ I.Incident b l ∧ I.Incident c l) →
    (∀ {p : I.Point} {l : I.Line} {π : I.Plane},
      I.Incident p l → I.LineInPlane l π → I.PointInPlane p π) →
    (∀ {a b : I.Point} {l : I.Line} {π : I.Plane},
      a ≠ b → I.Incident a l → I.Incident b l →
      I.PointInPlane a π → I.PointInPlane b π → I.LineInPlane l π) →
    (∀ π : I.Plane, (I.planeIncidence π).HasUniqueMeets) →
    (∀ π : I.Plane, ∃ a b c d : (I.planeIncidence π).Point,
      (I.planeIncidence π).Quadrangle a b c d) →
    Nonempty I.Plane →
    (∀ {a b c : I.Point}, I.toIncidenceStructure.Triangle a b c →
      ∃! π : I.Plane, I.PointInPlane a π ∧ I.PointInPlane b π ∧ I.PointInPlane c π) →
    (∀ π : I.Plane, ∃ p : I.Point, ¬ I.PointInPlane p π) →
    (∀ {π σ : I.Plane}, π ≠ σ →
      ∃ l : I.Line, ∀ p : I.Point, I.Incident p l ↔ I.PointInPlane p π ∧ I.PointInPlane p σ) →
    (∀ (l : I.Line) (π : I.Plane), ∃ p : I.Point, I.Incident p l ∧ I.PointInPlane p π) →
    ProjectiveSpace3.{u, v, w}

def spaceValue : spaceType.{u, v, w} := ProjectiveSpace3.mk

def embeddingType :=
  (P : ProjectivePlane.{u', v'}) → (S : ProjectiveSpace3.{u, v, w}) →
    (π : S.Plane) → IncidenceIso P.toIncidenceStructure (S.planeIncidence π) →
    PlaneEmbedding P S

def embeddingValue : embeddingType.{u', v', u, v, w} := @PlaneEmbedding.mk

def planeType := (S : ProjectiveSpace3.{u, v, w}) → S.Plane → ProjectivePlane.{u, v}

def planeValue : planeType.{u, v, w} := fun S π =>
  { toIncidenceStructure := S.planeIncidence π
    unique_join := by
      intro a b hab
      have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      obtain ⟨l, ⟨ha, hb⟩, hu⟩ := S.unique_join hne
      exact ⟨⟨l, S.join_in_plane hne ha hb a.property b.property⟩, ⟨ha, hb⟩,
        fun m hm => Subtype.ext (hu m.val hm)⟩
    unique_meet := S.plane_unique_meet π
    exists_quadrangle := S.plane_quadrangle π }

def thirdPoint : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {a b : S.Point} {l : S.Line},
    S.Incident a l → S.Incident b l →
      ∃ c : S.Point, S.Incident c l ∧ c ≠ a ∧ c ≠ b

def lineInPlaneOfTwoPoints : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {l : S.Line} {π : S.Plane} {a b : S.Point},
    a ≠ b → S.Incident a l → S.Incident b l → ¬ S.LineInPlane l π →
      S.PointInPlane a π → ¬ S.PointInPlane b π

def uniqueLinePlaneMeet : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {l : S.Line} {π : S.Plane},
    ¬ S.LineInPlane l π → ∃! p : S.Point, S.Incident p l ∧ S.PointInPlane p π

def coplanarLinesMeet : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {l m : S.Line} {π : S.Plane},
    l ≠ m → S.LineInPlane l π → S.LineInPlane m π →
      ∃! p : S.Point, S.Incident p l ∧ S.Incident p m

def planeOnLineAndPoint : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {l : S.Line} {p : S.Point},
    ¬ S.Incident p l → ∃! π : S.Plane, S.LineInPlane l π ∧ S.PointInPlane p π

def collinearInPlane : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) (π : S.Plane)
    (a b c : (S.planeIncidence π).Point),
      (S.planeIncidence π).Collinear a b c ↔ S.toIncidenceStructure.Collinear a.val b.val c.val

def planeIntersectionLine : Prop :=
  ∀ (S : ProjectiveSpace3.{u, v, w}) {π σ : S.Plane}, π ≠ σ →
    ∃! l : S.Line, S.LineInPlane l π ∧ S.LineInPlane l σ ∧
      ∀ p : S.Point, S.Incident p l ↔ S.PointInPlane p π ∧ S.PointInPlane p σ

end SpaceSpec
end JointGeometry
