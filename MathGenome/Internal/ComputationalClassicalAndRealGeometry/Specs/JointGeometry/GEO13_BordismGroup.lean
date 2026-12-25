import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Bordism
import Mathlib.Algebra.Module.ZMod

/-! The fixed-degree unoriented bordism quotient. -/

namespace Specs.JointGeometry.GEO13_BordismGroup

open _root_.JointGeometry.Smooth
open _root_.SmoothManifolds (ModelKind)
open GEO13_Bordism

universe u

/-- Equality of classes is specified separately by the existence of an actual
compact smooth bordism, using the induced smooth structure on its boundary. -/
def NType := ℕ → Type

def NValue : NType := fun d => Quot (@bordantValue d)

def classOfType := {d : ℕ} → Representative d → NValue d

def classOfValue : classOfType := fun {d} => Quot.mk (@bordantValue d)

def bordantReflType : Prop :=
  ∀ {d : ℕ} (A : Representative d), bordantValue A A

def bordantSymmType : Prop :=
  ∀ {d : ℕ} {A B : Representative d}, bordantValue A B → bordantValue B A

def bordantTransType : Prop :=
  ∀ {d : ℕ} {A B C : Representative d},
    bordantValue A B → bordantValue B C → bordantValue A C

def bordantSumType : Prop :=
  ∀ {d : ℕ} {A B C D : Representative d},
    bordantValue A B → bordantValue C D → bordantValue (sumValue A C) (sumValue B D)

def doubleBoundsType : Prop :=
  ∀ {d : ℕ} (A : Representative d), bordantValue (sumValue A A) (emptyValue d)

def classOfEqIffType : Prop :=
  ∀ {d : ℕ} (A B : Representative d),
    classOfValue A = classOfValue B ↔ HasBordism d A.manifold B.manifold

def classOfSurjectiveType : Prop :=
  ∀ d : ℕ, Function.Surjective (@classOfValue d)

/-- The expression of the class of any ordinary closed smooth manifold, on
carriers of any universe, via the corresponding coded representative. -/
def closedHasClassType : Prop :=
  ∀ {d : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d k M), IsClosedManifold S →
      ∃ c : NValue d, ∃ A : Representative d,
        Nonempty ((onePiece S).Diffeomorph A.manifold) ∧ classOfValue A = c

/-- The group and its scalar action are on the geometric quotient. Addition
and zero are the operations induced by disjoint union and the empty manifold. -/
def vectorSpaceType : Prop :=
  ∀ d : ℕ, ∃ G : AddCommGroup (NValue d),
    letI : AddCommGroup (NValue d) := G
    Nonempty (Module (ZMod 2) (NValue d)) ∧
      classOfValue (emptyValue d) = 0 ∧
      (∀ A B : Representative d,
        classOfValue (sumValue A B) = classOfValue A + classOfValue B) ∧
      ∀ x : NValue d, x + x = 0

end Specs.JointGeometry.GEO13_BordismGroup
