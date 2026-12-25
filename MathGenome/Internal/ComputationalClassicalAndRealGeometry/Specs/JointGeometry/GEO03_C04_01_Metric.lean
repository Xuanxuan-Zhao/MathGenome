import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Data.Set.Defs

/-! Coordinate metric assertions of GEO03-C04-01. -/

namespace JointGeometry.CoordinateMetric

universe u

abbrev Plane (F : Type u) := F × F

section Field

variable {F : Type u} [Field F]

/-- The affine line parametrization, used with a nonzero direction. -/
def affineLine (P v : Plane F) : Set (Plane F) :=
  {X | ∃ t : F, X = P + t • v}

/-- The distinct vertices are not collinear. -/
def Nondegenerate (A B C : Plane F) : Prop :=
  A ≠ B ∧ C ∉ affineLine A (B - A)

end Field

section OrderedField

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The ray of origin `A` and nonzero direction `v`, including its origin. -/
def ray (A v : Plane F) : Set (Plane F) :=
  {X | ∃ s : F, 0 ≤ s ∧ X = A + s • v}

namespace Spec

def squareRootHypothesisType := ∀ (F : Type u) [Field F] [LinearOrder F], Prop

def squareRootHypothesis : squareRootHypothesisType.{u} :=
  fun F _ _ => ∀ a : F, 0 < a → ∃ b : F, b ^ 2 = a

def dotType := ∀ {F : Type u} [Field F], Plane F → Plane F → F

def dot : dotType.{u} := fun x y => x.1 * y.1 + x.2 * y.2

def squaredLengthType := ∀ {F : Type u} [Field F], Plane F → F

def squaredLength : squaredLengthType.{u} := fun x => x.1 ^ 2 + x.2 ^ 2

def segmentCongruenceType := ∀ {F : Type u} [Field F], Plane F → Plane F → Plane F → Plane F → Prop

def segmentCongruence : segmentCongruenceType.{u} :=
  fun A B A' B' => squaredLength (B - A) = squaredLength (B' - A')

def rootType := ∀ {F : Type u} [Field F] [LinearOrder F], F → F

/-- The nonnegative root when it exists. The default value is immaterial on
the nonnegative inputs of a field satisfying `squareRootHypothesis`. -/
noncomputable def root : rootType.{u} := fun x => by
  classical
  exact if h : ∃ y, 0 ≤ y ∧ y ^ 2 = x then Classical.choose h else 0

def lengthType := ∀ {F : Type u} [Field F] [LinearOrder F], Plane F → F

noncomputable def length : lengthType.{u} := fun x => root (squaredLength x)

def angleType := ∀ {F : Type u} [Field F] [LinearOrder F], Plane F → Plane F → F

/-- The normalized dot product of the two nonzero side vectors. -/
noncomputable def normalizedDot : angleType.{u} :=
  fun x y => dot x y / (length x * length y)

def rootCorrect : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    squareRootHypothesis F → ∀ x : F, 0 ≤ x → 0 ≤ root x ∧ root x ^ 2 = x

def segmentTransport : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    squareRootHypothesis F → ∀ (A v : Plane F) (r : F), v ≠ 0 → 0 < r →
      ∃! X : Plane F, X ∈ ray A v ∧ squaredLength (X - A) = r ^ 2

def sas : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    squareRootHypothesis F → ∀ (A B C A' B' C' : Plane F),
      Nondegenerate A B C → Nondegenerate A' B' C' →
      segmentCongruence A B A' B' → segmentCongruence A C A' C' →
      normalizedDot (B - A) (C - A) = normalizedDot (B' - A') (C' - A') →
      ∃ e : Plane F ≃ₗ[F] Plane F,
        (∀ x y, dot (e x) (e y) = dot x y) ∧
        A' + e (A - A) = A' ∧ A' + e (B - A) = B' ∧ A' + e (C - A) = C'

def lineCircle : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    squareRootHypothesis F → ∀ (C : Plane F) (r : F) (P v : Plane F),
      0 < r → v ≠ 0 → squaredLength (P - C) < r ^ 2 →
      ∃ X Y : Plane F, X ≠ Y ∧ ∀ Z : Plane F,
        (Z ∈ affineLine P v ∧ squaredLength (Z - C) = r ^ 2) ↔ Z = X ∨ Z = Y

end Spec
end OrderedField
end JointGeometry.CoordinateMetric
