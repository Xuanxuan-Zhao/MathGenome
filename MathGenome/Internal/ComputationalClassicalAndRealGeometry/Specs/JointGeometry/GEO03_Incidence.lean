import Mathlib.Logic.Equiv.Defs

/-! Abstract point-line incidence for GEO-03, Chapter 4. -/

namespace JointGeometry

universe u v u' v'

structure IncidenceStructure where
  Point : Type u
  Line : Type v
  Incident : Point → Line → Prop

namespace IncidenceStructure

variable (I : IncidenceStructure.{u, v})

/-- Three points are collinear if a single line contains all three. -/
def Collinear (a b c : I.Point) : Prop :=
  ∃ l : I.Line, I.Incident a l ∧ I.Incident b l ∧ I.Incident c l

/-- A triangle consists of three distinct, noncollinear points. -/
def Triangle (a b c : I.Point) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ I.Collinear a b c

/-- A quadrangle consists of four distinct points, no three on a line. -/
def Quadrangle (a b c d : I.Point) : Prop :=
  I.Triangle a b c ∧ I.Triangle a b d ∧ I.Triangle a c d ∧ I.Triangle b c d

/-- Parallel lines are equal or have no common point. -/
def Parallel (l m : I.Line) : Prop :=
  l = m ∨ ¬ (∃ p : I.Point, I.Incident p l ∧ I.Incident p m)

def HasUniqueJoins : Prop :=
  ∀ {a b : I.Point}, a ≠ b → ∃! l : I.Line, I.Incident a l ∧ I.Incident b l

def HasUniqueMeets : Prop :=
  ∀ {l m : I.Line}, l ≠ m → ∃! p : I.Point, I.Incident p l ∧ I.Incident p m

def HasUniqueParallels : Prop :=
  ∀ (l : I.Line) (p : I.Point), ¬ I.Incident p l →
    ∃! m : I.Line, I.Incident p m ∧ I.Parallel m l

/-- Delete a line and its incident points, with incidence inherited by restriction. -/
def deleteLine (H : I.Line) : IncidenceStructure.{u, v} where
  Point := {p : I.Point // ¬ I.Incident p H}
  Line := {l : I.Line // l ≠ H}
  Incident p l := I.Incident p.val l.val

end IncidenceStructure

structure AffinePlane extends IncidenceStructure.{u, v} where
  unique_join : toIncidenceStructure.HasUniqueJoins
  unique_parallel : toIncidenceStructure.HasUniqueParallels
  exists_triangle : ∃ a b c : Point, toIncidenceStructure.Triangle a b c

structure ProjectivePlane extends IncidenceStructure.{u, v} where
  unique_join : toIncidenceStructure.HasUniqueJoins
  unique_meet : toIncidenceStructure.HasUniqueMeets
  exists_quadrangle : ∃ a b c d : Point, toIncidenceStructure.Quadrangle a b c d

/-- An incidence isomorphism is a pair of point and line equivalences
preserving and reflecting incidence. -/
structure IncidenceIso (I : IncidenceStructure.{u, v}) (J : IncidenceStructure.{u', v'}) where
  pointEquiv : I.Point ≃ J.Point
  lineEquiv : I.Line ≃ J.Line
  incident_iff : ∀ (p : I.Point) (l : I.Line),
    J.Incident (pointEquiv p) (lineEquiv l) ↔ I.Incident p l

/-- The common join operation for any incidence structure with unique joins. -/
noncomputable def IncidenceStructure.join (I : IncidenceStructure.{u, v})
    (hJoin : I.HasUniqueJoins) {a b : I.Point} (hab : a ≠ b) : I.Line :=
  Classical.choose (hJoin hab)

noncomputable def AffinePlane.join (A : AffinePlane.{u, v})
    {a b : A.Point} (hab : a ≠ b) : A.Line :=
  A.toIncidenceStructure.join A.unique_join hab

noncomputable def ProjectivePlane.join (P : ProjectivePlane.{u, v})
    {a b : P.Point} (hab : a ≠ b) : P.Line :=
  P.toIncidenceStructure.join P.unique_join hab

noncomputable def ProjectivePlane.meet (P : ProjectivePlane.{u, v})
    {l m : P.Line} (hlm : l ≠ m) : P.Point :=
  Classical.choose (P.unique_meet hlm)

namespace IncidenceSpec
-- These definitions name universe-polymorphic types for the binding checks.
set_option linter.checkUnivs false

def incidenceType := (X : Type u) → (L : Type v) → (X → L → Prop) → IncidenceStructure.{u, v}
def incidenceValue : incidenceType.{u, v} := IncidenceStructure.mk

def affinePlaneType :=
  (I : IncidenceStructure.{u, v}) →
    I.HasUniqueJoins →
    I.HasUniqueParallels →
    (∃ a b c : I.Point, I.Triangle a b c) →
    AffinePlane.{u, v}

def affinePlaneValue : affinePlaneType.{u, v} := AffinePlane.mk

def projectivePlaneType :=
  (I : IncidenceStructure.{u, v}) →
    I.HasUniqueJoins →
    I.HasUniqueMeets →
    (∃ a b c d : I.Point, I.Quadrangle a b c d) →
    ProjectivePlane.{u, v}

def projectivePlaneValue : projectivePlaneType.{u, v} := ProjectivePlane.mk

def isoType :=
  (I : IncidenceStructure.{u, v}) → (J : IncidenceStructure.{u', v'}) →
    (f : I.Point ≃ J.Point) → (g : I.Line ≃ J.Line) →
    (∀ p l, J.Incident (f p) (g l) ↔ I.Incident p l) →
    IncidenceIso I J

def isoValue : isoType.{u, v, u', v'} := @IncidenceIso.mk

def deletionType := (P : ProjectivePlane.{u, v}) → P.Line → IncidenceStructure.{u, v}

def deletionValue : deletionType.{u, v} := fun P H =>
  { Point := {p : P.Point // ¬ P.Incident p H}
    Line := {l : P.Line // l ≠ H}
    Incident := fun p l => P.Incident p.val l.val }

def joinCharacterization : Prop :=
  ∀ (I : IncidenceStructure.{u, v}) (hJoin : I.HasUniqueJoins)
    {a b : I.Point} (hab : a ≠ b) (l : I.Line),
    l = I.join hJoin hab ↔ I.Incident a l ∧ I.Incident b l

def meetCharacterization : Prop :=
  ∀ (P : ProjectivePlane.{u, v}) {l m : P.Line} (hlm : l ≠ m) (p : P.Point),
    p = P.meet hlm ↔ P.Incident p l ∧ P.Incident p m

def collinearTransport : Prop :=
  ∀ {I : IncidenceStructure.{u, v}} {J : IncidenceStructure.{u', v'}}
    (e : IncidenceIso I J) (a b c : I.Point),
    J.Collinear (e.pointEquiv a) (e.pointEquiv b) (e.pointEquiv c) ↔ I.Collinear a b c

def joinTransport : Prop :=
  ∀ {I : IncidenceStructure.{u, v}} {J : IncidenceStructure.{u', v'}}
    (e : IncidenceIso I J) (hI : I.HasUniqueJoins) (hJ : J.HasUniqueJoins)
    {a b : I.Point} (hab : a ≠ b),
    e.lineEquiv (I.join hI hab) =
      J.join hJ (show e.pointEquiv a ≠ e.pointEquiv b from
        fun h => hab (e.pointEquiv.injective h))

def meetTransport : Prop :=
  ∀ {P : ProjectivePlane.{u, v}} {Q : ProjectivePlane.{u', v'}}
    (e : IncidenceIso P.toIncidenceStructure Q.toIncidenceStructure)
    {l m : P.Line} (hlm : l ≠ m),
    e.pointEquiv (P.meet hlm) =
      Q.meet (show e.lineEquiv l ≠ e.lineEquiv m from
        fun h => hlm (e.lineEquiv.injective h))

end IncidenceSpec
end JointGeometry
