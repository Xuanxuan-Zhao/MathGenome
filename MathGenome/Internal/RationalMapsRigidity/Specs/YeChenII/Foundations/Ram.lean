import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section

namespace YeChenII.RamSpec

open DiskSpec (S sphereFinite sphereInfty)
open RatdefsSpec HomogeneousSpec DegreeDefsSpec Polynomial
open scoped BigOperators

abbrev binaryPartialX_type := {d : ℕ} → BinaryForm d → BinaryForm (d - 1)
abbrev binaryPartialY_type := binaryPartialX_type

/-- The coefficients of the formal partial derivative in the first variable. -/
def binaryPartialX : binaryPartialX_type := fun A i =>
  (i.val + 1 : ℂ) * (dehomogenize A).coeff (i.val + 1)

/-- The coefficients of the formal partial derivative in the second variable. -/
def binaryPartialY : binaryPartialY_type := fun {d} A i =>
  ((d : ℂ) - (i.val : ℂ)) * (dehomogenize A).coeff i.val

abbrev binaryJacobian_type := {d : ℕ} → HomogeneousPair d → BinaryForm (2 * d - 2)

/-- The degree-(2d−2) form obtained by homogenizing the affine Euler formula. -/
def binaryJacobian : binaryJacobian_type := fun {d} M =>
  let P := dehomogenize M.1
  let Q := dehomogenize M.2
  homogenize (2 * d - 2) (C (d : ℂ) * (P.derivative * Q - P * Q.derivative))

def binaryJacobian_determinant_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (M : HomogeneousPair d) (X Y : ℂ),
    evalBinaryForm (binaryJacobian M) X Y =
      evalBinaryForm (binaryPartialX M.1) X Y * evalBinaryForm (binaryPartialY M.2) X Y -
      evalBinaryForm (binaryPartialY M.1) X Y * evalBinaryForm (binaryPartialX M.2) X Y

def binaryJacobian_euler_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (M : HomogeneousPair d),
    dehomogenize (binaryJacobian M) =
      C (d : ℂ) * ((dehomogenize M.1).derivative * dehomogenize M.2 -
        dehomogenize M.1 * (dehomogenize M.2).derivative)

abbrev binaryRootMultiplicity_type := {d : ℕ} → BinaryForm d → S → ℕ

/-- The polynomial root multiplicity in the affine chart (z,1) or (1,w). -/
def binaryRootMultiplicity : binaryRootMultiplicity_type := fun {d} A p =>
  OnePoint.elim p (rootMultiplicity 0 ((dehomogenize A).reflect d))
    (fun z => rootMultiplicity z (dehomogenize A))

def binaryJacobian_ne_zero_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ M : AdmissiblePair d, binaryJacobian M.val ≠ 0

def binaryJacobian_divisor_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (M : AdmissiblePair d) (p : S),
    binaryRootMultiplicity (binaryJacobian M.val) p =
      localDegree (evalHomogeneousPair M) p - 1

def rat_total_ramification_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d, ∃ C : Finset S,
    (∀ p, p ∈ C ↔ p ∈ criticalSet Set.univ f.val) ∧
      ∑ p ∈ C, (localDegree f.val p - 1) = 2 * d - 2

def rat_exists_two_critical_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ f : Rat d, ∃ p q : S,
    p ≠ q ∧ p ∈ criticalSet Set.univ f.val ∧ q ∈ criticalSet Set.univ f.val

def rat_iterate_localDegree_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (n : ℕ) (p : S),
    localDegree (ratIterate f n) p =
      ∏ j ∈ Finset.range n, localDegree f.val (ratIterate f j p)

end YeChenII.RamSpec
