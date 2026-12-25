import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Finite labelled configurations in a projective plane

GEO03-D03-03 uses geometric assignments of point and line labels, with
specified relations and optional fixed data. GEO03-D03-04 uses the same
assignments, allowing labels to coincide unless a listed constraint forbids it.
-/

namespace JointGeometry.RealizationSpec

abbrev Coordinates (F : Type*) := Fin 3 → F

abbrev NonzeroCoordinates (F : Type*) [Zero F] := {v : Coordinates F // v ≠ 0}

/-- The projective points of the three-dimensional coordinate space. -/
abbrev Point (F : Type*) [Field F] := Projectivization F (Coordinates F)

/-- The lines of the projective plane, represented by their vector subspaces. -/
abbrev Line (F : Type*) [Field F] :=
  {U : Submodule F (Coordinates F) // ProjectiveSpec.IsLine U}

section Geometry

variable {F : Type*} [Field F]

/-- The point represented by a nonzero homogeneous vector. -/
def pointOfCoordinates (v : NonzeroCoordinates F) : Point F :=
  Projectivization.mk F v.val v.property

/-- The line given by the kernel of a nonzero homogeneous covector. -/
noncomputable def lineOfCoordinates (v : NonzeroCoordinates F) : Line F := by
  let f := dotProductEquiv F (Fin 3) v.val
  have hf : f ≠ 0 := by
    intro h
    exact v.property ((dotProductEquiv F (Fin 3)).injective (h.trans (map_zero _).symm))
  refine ⟨LinearMap.ker f, ?_⟩
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank F (LinearMap.ker f) = 2
  have hdim : Module.finrank F (Coordinates F) = 3 := by
    exact Module.finrank_fin_fun F
  rw [hdim] at h
  omega

/-- The coordinatewise inclusion of a coefficient subfield preserves nonzero triples. -/
def includeCoordinates (S : Subfield F) (v : NonzeroCoordinates S) : NonzeroCoordinates F :=
  ⟨fun i => (v.val i : F), fun h => v.property (funext fun i =>
    Subtype.ext (congrFun h i))⟩

/-- Incidence in the projective plane is point-subspace inclusion. -/
def Incident (p : Point F) (l : Line F) : Prop :=
  p ∈ ProjectiveSpec.pointSet l.val

end Geometry

/-- A finite list of requirements with fixed homogeneous data over `S`.
Empty lists allow any kind of requirement to be absent. -/
structure Configuration {F : Type*} [Field F] (S : Subfield F)
    (P L : Type*) [Finite P] [Finite L] where
  incidences : List (P × L) := []
  nonincidences : List (P × L) := []
  distinctPoints : List (P × P) := []
  distinctLines : List (L × L) := []
  fixedPoints : List (P × NonzeroCoordinates S) := []
  fixedLines : List (L × NonzeroCoordinates S) := []

/-- A geometric interpretation of both sets of labels. -/
structure Assignment (F : Type*) [Field F] (P L : Type*) where
  point : P → Point F
  line : L → Line F

section Realizations

variable {F : Type*} [Field F] {S : Subfield F} {P L : Type*}

/-- Satisfaction of the listed incidences, nonincidences, inequalities and fixed classes. -/
def IsRealization [Finite P] [Finite L] (C : Configuration S P L)
    (a : Assignment F P L) : Prop :=
  (∀ q ∈ C.incidences, Incident (a.point q.1) (a.line q.2)) ∧
  (∀ q ∈ C.nonincidences, ¬ Incident (a.point q.1) (a.line q.2)) ∧
  (∀ q ∈ C.distinctPoints, a.point q.1 ≠ a.point q.2) ∧
  (∀ q ∈ C.distinctLines, a.line q.1 ≠ a.line q.2) ∧
  (∀ q ∈ C.fixedPoints, a.point q.1 = pointOfCoordinates (includeCoordinates S q.2)) ∧
  (∀ q ∈ C.fixedLines, a.line q.1 = lineOfCoordinates (includeCoordinates S q.2))

/-- A choice of homogeneous coordinates for a chart. The first two coordinates
give the ordered affine axes, and the last cuts out the line at infinity. -/
abbrev OrientedChart (F : Type*) [Field F] := Coordinates F ≃ₗ[F] Coordinates F

/-- The vector represents the point in the given chart and has last coordinate one. -/
def IsNormalizedRepresentative (chart : OrientedChart F) (p : Point F)
    (v : Coordinates F) : Prop :=
  ∃ hv : v ≠ 0, v 2 = 1 ∧ ProjectiveSpec.projectivity chart p = Projectivization.mk F v hv

/-- The requested sign is the sign of the determinant of the three normalized rows.
Each of the three points must belong to the specified chart. -/
def HasOrientation [LinearOrder F] [IsStrictOrderedRing F] (chart : OrientedChart F)
    (p q r : Point F) (s : SignType) : Prop :=
  ∃ u v w : Coordinates F,
    IsNormalizedRepresentative chart p u ∧
    IsNormalizedRepresentative chart q v ∧
    IsNormalizedRepresentative chart r w ∧
    SignType.sign (Matrix.det ![u, v, w]) = s

/-- A required sign on an ordered triple of point labels. -/
structure OrientationConstraint (P : Type*) where
  first : P
  second : P
  third : P
  sign : SignType

/-- A realization satisfying the additional chart and sign requirements.
The empty list imposes no orientation conditions. -/
def IsOrientedRealization [LinearOrder F] [IsStrictOrderedRing F] [Finite P] [Finite L]
    (C : Configuration S P L) (chart : OrientedChart F) (signs : List (OrientationConstraint P))
    (a : Assignment F P L) : Prop :=
  IsRealization C a ∧
  ∀ q ∈ signs, HasOrientation chart (a.point q.first) (a.point q.second) (a.point q.third) q.sign

end Realizations

/-! Expected declaration types for the public interface. -/

universe u v w

set_option linter.checkUnivs false

def coordinatesType := Type u → Type u
def nonzeroCoordinatesType := (F : Type u) → [Zero F] → Type u
def planeObjectType := (F : Type u) → [Field F] → Type u
def pointOfCoordinatesType := ∀ {F : Type*} [Field F], NonzeroCoordinates F → Point F
def lineOfCoordinatesType := ∀ {F : Type*} [Field F], NonzeroCoordinates F → Line F
def includeCoordinatesType :=
  ∀ {F : Type*} [Field F] (S : Subfield F), NonzeroCoordinates S → NonzeroCoordinates F
def incidentType := ∀ {F : Type*} [Field F], Point F → Line F → Prop
def configurationType := ∀ {F : Type u} [Field F] (_S : Subfield F)
  (P : Type v) (L : Type w) [Finite P] [Finite L], Type (max u v w)
def assignmentType :=
  ∀ (F : Type u) [Field F] (_P : Type v) (_L : Type w), Type (max u v w)
def isRealizationType := ∀ {F : Type*} [Field F] {S : Subfield F} {P L : Type*}
  [Finite P] [Finite L], Configuration S P L → Assignment F P L → Prop
def isNormalizedRepresentativeType := ∀ {F : Type*} [Field F],
  OrientedChart F → Point F → Coordinates F → Prop
def hasOrientationType := ∀ {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
  OrientedChart F → Point F → Point F → Point F → SignType → Prop
def orientationConstraintType := Type u → Type u
def isOrientedRealizationType := ∀ {F : Type*} [Field F] {S : Subfield F} {P L : Type*}
  [LinearOrder F] [IsStrictOrderedRing F] [Finite P] [Finite L],
  Configuration S P L → OrientedChart F → List (OrientationConstraint P) →
  Assignment F P L → Prop

-- Definition-valued names for checking the exported type aliases.
abbrev configurationValue := @Configuration
abbrev assignmentValue := @Assignment
abbrev orientationConstraintValue := OrientationConstraint

end JointGeometry.RealizationSpec
