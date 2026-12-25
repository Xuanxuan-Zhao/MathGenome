import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Incidence
import Mathlib.Algebra.Order.Field.Basic

/-! The ordered-field coordinate model of GEO03-C04-01. -/

namespace JointGeometry.CoordinateOrder

universe u

/-- Lines in normalized equation form: (x=c) or (y=mx+c). -/
inductive Line (F : Type u) where
  | vertical (c : F)
  | graph (m c : F)

variable {F : Type u}

/-- An affine equation for a line, vanishing precisely on the line. -/
def Line.eval [Field F] (l : Line F) (p : F × F) : F :=
  match l with
  | .vertical c => p.1 - c
  | .graph m c => p.2 - m * p.1 - c

def incidence (F : Type u) [Field F] : IncidenceStructure.{u, u} :=
  ⟨F × F, Line F, fun p l => l.eval p = 0⟩

/-- The point with parameter (t) in the affine coordinate with origin (a)
and direction (v). -/
def linePoint [Field F] (a v : F × F) (t : F) : F × F :=
  (a.1 + t * v.1, a.2 + t * v.2)

/-- The affine combination ((1-t)a+tc). -/
def interpolate [Field F] (a c : F × F) (t : F) : F × F :=
  ((1 - t) * a.1 + t * c.1, (1 - t) * a.2 + t * c.2)

def StrictBetween [Field F] [LinearOrder F] (a b c : F × F) : Prop :=
  a ≠ c ∧ ∃ t : F, 0 < t ∧ t < 1 ∧ b = interpolate a c t

def MeetsOpenSide [Field F] [LinearOrder F] (l : Line F) (a b : F × F) : Prop :=
  ∃ p : F × F, StrictBetween a p b ∧ (incidence F).Incident p l

namespace Spec

def affineAxioms : Prop :=
  ∀ (F : Type u) [Field F],
    (incidence F).HasUniqueJoins ∧ (incidence F).HasUniqueParallels ∧
      ∃ a b c : F × F, (incidence F).Triangle a b c

def lineHasParametrization : Prop :=
  ∀ (F : Type u) [Field F] (l : Line F),
    ∃ a v : F × F, v ≠ (0, 0) ∧
      ∀ p : F × F, (incidence F).Incident p l ↔ ∃ t : F, p = linePoint a v t

def parametrizationIsLine : Prop :=
  ∀ (F : Type u) [Field F] (a v : F × F), v ≠ (0, 0) →
    ∃! l : Line F,
      ∀ p : F × F, (incidence F).Incident p l ↔ ∃ t : F, p = linePoint a v t

def strictParameterTest : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F), a ≠ c →
    (StrictBetween a b c ↔ ∃! t : F, 0 < t ∧ t < 1 ∧ b = interpolate a c t)

def betweennessOnLine : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F) (l : Line F),
    StrictBetween a b c → (incidence F).Incident a l → (incidence F).Incident c l →
    (incidence F).Incident b l

def betweennessInLineCoordinates : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a v : F × F), v ≠ (0, 0) → ∀ s t r : F,
    StrictBetween (linePoint a v s) (linePoint a v t) (linePoint a v r) ↔
      (s < t ∧ t < r) ∨ (r < t ∧ t < s)

def betweennessReversal : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c : F × F), StrictBetween a b c ↔ StrictBetween c b a

def openSideSignTest : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (l : Line F) (a b : F × F), a ≠ b →
    ¬ (incidence F).Incident a l → ¬ (incidence F).Incident b l →
    (MeetsOpenSide l a b ↔
      (l.eval a < 0 ∧ 0 < l.eval b) ∨ (l.eval b < 0 ∧ 0 < l.eval a))

def pasch : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (l : Line F) (a b c : F × F), (incidence F).Triangle a b c →
    ¬ (incidence F).Incident a l → ¬ (incidence F).Incident b l →
    ¬ (incidence F).Incident c l → MeetsOpenSide l a b →
    (MeetsOpenSide l a c ∧ ¬ MeetsOpenSide l b c) ∨
      (MeetsOpenSide l b c ∧ ¬ MeetsOpenSide l a c)

end Spec
end JointGeometry.CoordinateOrder
