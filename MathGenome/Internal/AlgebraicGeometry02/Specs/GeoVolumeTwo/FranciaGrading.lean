import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Veronese
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IsAlgClosed.Basic

open AlgebraicGeometry MvPolynomial
open Specs.GeoVolumeTwo.Veronese
open GeoVolumeTwo
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.FranciaGrading

variable (k : Type u) [Field k]
abbrev R := MvPolynomial (Fin 4) k
def w : Fin 4 → ℤ := ![1,1,-1,-2]
abbrev x (i : Fin 2) : R k := X (i.castLE (by decide : 2 ≤ 4))
abbrev y : R k := X 2
abbrev z : R k := X 3

def A : Subalgebra k (R k) where
  __ := weightedHomogeneousSubmodule k w 0
  one_mem' := isWeightedHomogeneous_one k w
  mul_mem' := fun {_ _} h g => by
    simpa using (show IsWeightedHomogeneous w _ (0 : ℤ) from h).mul
      (show IsWeightedHomogeneous w _ (0 : ℤ) from g)
  algebraMap_mem' := isWeightedHomogeneous_C w

def invariants : Set (R k) :=
  Set.range (fun i => x k i * y k) ∪ Set.range (fun p : Fin 2 × Fin 2 => x k p.1 * x k p.2 * z k)

def degree (neg : Bool) (n : ℕ) : ℤ := if neg then -(n : ℤ) else n

def piece (neg : Bool) (B : Subring (R k)) (n : ℕ) : AddSubgroup B :=
  (weightedHomogeneousSubmodule k w (degree neg n)).toAddSubgroup.comap B.subtype.toAddMonoidHom

structure Side (neg : Bool) where
  ring : Subring (R k)
  contains : ∀ n, ∀ f : R k, IsWeightedHomogeneous w f (degree neg n) → f ∈ ring
  grading : GradedRing (piece k neg ring)
attribute [instance] Side.grading
variable {k} {neg : Bool}
abbrev Side.gr (S : Side k neg) := piece k neg S.ring

def Side.base (S : Side k neg) : Prop :=
  ∃ e : S.gr 0 ≃+* A k, ∀ f, (e f : R k) = (f.val : R k)

def Side.geometry (S : Side k neg) : Prop :=
  Standard S.gr 2 ∧ ClassicallyProjective (Proj.toSpecZero S.gr) ∧
    ∃ L : LineBundle (Proj S.gr), Twist S.gr 2 L ∧
      IsVeryAmple (Proj.toSpecZero S.gr) L ∧ IsRelativelyAmple (Proj.toSpecZero S.gr) L

def positive (S : Side k false) : Prop :=
  ∃ a : Fin 2 → S.ring, (∀ i, (a i : R k) = x k i ∧ a i ∈ S.gr 1) ∧
    Algebra.adjoin (S.gr 0) (Set.range a) = ⊤ ∧ Standard S.gr 1 ∧
    (⨆ i, Proj.basicOpen S.gr (a i)) = ⊤

def negative (S : Side k true) : Prop :=
  ∃ (b c : S.ring) (a : Fin 2 → S.ring),
    (b : R k) = y k ∧ b ∈ S.gr 1 ∧ (c : R k) = z k ∧ c ∈ S.gr 2 ∧
    (∀ i, (a i : R k) = x k i * z k ∧ a i ∈ S.gr 1) ∧
    Algebra.adjoin (S.gr 0) (insert b (insert c (Set.range a))) = ⊤ ∧
    Proj.basicOpen S.gr b ⊔ Proj.basicOpen S.gr c = ⊤

def result : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
    A k = Algebra.adjoin k (invariants k) ∧ IsDomain (A k) ∧ IsIntegrallyClosed (A k) ∧
    (∀ neg, Nonempty (Side k neg)) ∧
    (∀ neg (S : Side k neg), S.base ∧ S.geometry) ∧
    (∀ S : Side k false, positive S) ∧ (∀ S : Side k true, negative S)

end Specs.GeoVolumeTwo.FranciaGrading
