import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.FieldTheory.IsRealClosed.Basic

namespace Specs.JointGeometry.GEO13_C02_04

open _root_.JointGeometry.OrderedRing
open Specs.JointGeometry.GEO13 (IsPrimeCone coneSupport)

universe u v

/-- Existence for a finite Boolean combination of polynomial sign tests descends
from any ordered field extension to the real closed coefficient field. -/
def OrderedExtensionDescent : Prop :=
  ∀ {R : Type u} {F : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (e : R →+* F), StrictMono e →
    ∀ {n : ℕ} (φ : Formula R n), φ.IsQF →
      (∃ y : Fin n → F, φ.realize e y) →
      ∃ x : Fin n → R, φ.realize (RingHom.id R) x

/-- The strict, weak and zero comparisons to zero. -/
inductive Comparison where
  | lt | le | eq | ge | gt

def Comparison.holds {R : Type*} [Zero R] [LE R] [LT R] : Comparison → R → Prop
  | .lt, a => a < 0
  | .le, a => a ≤ 0
  | .eq, a => a = 0
  | .ge, a => 0 ≤ a
  | .gt, a => 0 < a

def Comparison.holdsAtCone {A : Type*} [CommRing A] (P : Set A) :
    Comparison → A → Prop
  | .lt, a => -a ∈ P ∧ a ∉ P
  | .le, a => -a ∈ P
  | .eq, a => a ∈ coneSupport P
  | .ge, a => a ∈ P
  | .gt, a => a ∈ P ∧ -a ∉ P

/-- Every finite family of signs holding at a prime cone is realized
simultaneously at one point over the real closed coefficient field. -/
def PrimeConeSigns : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n k : ℕ} (P : Set (MvPolynomial (Fin n) R)), IsPrimeCone P →
    ∀ (p : Fin k → MvPolynomial (Fin n) R) (s : Fin k → Comparison),
      (∀ j, (s j).holdsAtCone P (p j)) →
      ∃ x : Fin n → R, ∀ j, (s j).holds (MvPolynomial.eval x (p j))

end Specs.JointGeometry.GEO13_C02_04
