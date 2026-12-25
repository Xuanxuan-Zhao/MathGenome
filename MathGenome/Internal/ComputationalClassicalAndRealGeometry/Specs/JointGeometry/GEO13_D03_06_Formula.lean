import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Gram
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Rat.Cast.Order

/-! The bounded coefficient and point tests for GEO13-D03-06. -/

namespace Specs.JointGeometry.GEO13_D03_06_Formula

open _root_.JointGeometry.BoundedGram (Index ofCoefficients)
open MvPolynomial

noncomputable section

universe u

variable {n k B : ℕ} {R : Type*}

/-- The free square sum uses the block `none`. Each `some i` is the block for
the single generator `g i`. -/
abbrev SquareSlot (n k B : ℕ) := Option (Fin k) × Fin (Nat.choose (n + B) n)

/-- Coefficients of the padded square lists, followed by the sample coordinates. -/
abbrev Variable (n k B : ℕ) := (SquareSlot n k B × Index n B) ⊕ Fin n

abbrev RationalPolynomial (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev TestPolynomial (n k B : ℕ) := MvPolynomial (Variable n k B) ℚ

/-- The displayed quadratic module identity, with a separate finite list per block. -/
def SquareIdentity [CommRing R] (p : MvPolynomial (Fin n) R)
    (g : Fin k → MvPolynomial (Fin n) R) {m : Option (Fin k) → ℕ}
    (q : ∀ b, Fin (m b) → MvPolynomial (Fin n) R) : Prop :=
  p = (∑ j, q none j ^ 2) + ∑ i, (∑ j, q (some i) j ^ 2) * g i

def HasBoundedIdentity [CommRing R] (p : MvPolynomial (Fin n) R)
    (g : Fin k → MvPolynomial (Fin n) R) (B : ℕ) : Prop :=
  ∃ (m : Option (Fin k) → ℕ) (q : ∀ b, Fin (m b) → MvPolynomial (Fin n) R),
    (∀ b j, (q b j).totalDegree ≤ B) ∧ SquareIdentity p g q

/-- The original polynomial variables remain formal. Each coefficient of
this residual is itself a rational polynomial in the test variables. -/
def residual (B : ℕ) (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l : ℚ) :
    MvPolynomial (Fin n) (TestPolynomial n k B) :=
  let q (b : Option (Fin k)) (j : Fin (Nat.choose (n + B) n)) :=
    ofCoefficients (fun e : Index n B => X (Sum.inl ((b, j), e)) : Index n B → TestPolynomial n k B)
  MvPolynomial.map C (f - C l) -
    ((∑ j, q none j ^ 2) + ∑ i, (∑ j, q (some i) j ^ 2) * MvPolynomial.map C (g i))

/-- Coefficients at all exponents in the residual's support must vanish.
Every other coefficient is identically zero. -/
def equations (B : ℕ) (f : RationalPolynomial n)
    (g : Fin k → RationalPolynomial n) (l : ℚ) :
    Multiset (TestPolynomial n k B) :=
  (residual B f g l).support.val.map (residual B f g l).coeff

def nonnegativeTest (B : ℕ) (g : Fin k → RationalPolynomial n) (i : Fin k) :
    TestPolynomial n k B :=
  rename Sum.inr (g i)

def positiveTest (k B : ℕ) (f : RationalPolynomial n) (l ε : ℚ) :
    TestPolynomial n k B :=
  C (l + ε) - rename Sum.inr f

/-- The conjunction of the finite rational polynomial equations and sign tests. -/
def Realizes [Field R] [LinearOrder R] [IsStrictOrderedRing R] (B : ℕ)
    (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (l ε : ℚ)
    (z : Variable n k B → R) : Prop :=
  let v := eval₂Hom (Rat.castHom R) z
  (∀ e ∈ equations B f g l, v e = 0) ∧
  (∀ i, 0 ≤ v (nonnegativeTest B g i)) ∧
  0 < v (positiveTest k B f l ε)

/-- Read a square constituent from its assigned coefficients. -/
def decodedSquare [CommRing R] (z : Variable n k B → R) (b : Option (Fin k))
    (j : Fin (Nat.choose (n + B) n)) : MvPolynomial (Fin n) R :=
  ofCoefficients (fun e : Index n B => z (Sum.inl ((b, j), e)))

def VariableType := ℕ → ℕ → ℕ → Type

def SquareIdentityType :=
  ∀ {n k : ℕ} {R : Type u} [CommRing R],
    MvPolynomial (Fin n) R → (Fin k → MvPolynomial (Fin n) R) →
    {m : Option (Fin k) → ℕ} → (∀ b, Fin (m b) → MvPolynomial (Fin n) R) → Prop

def HasBoundedIdentityType :=
  ∀ {n k : ℕ} {R : Type u} [CommRing R],
    MvPolynomial (Fin n) R → (Fin k → MvPolynomial (Fin n) R) → ℕ → Prop

def residualType :=
  ∀ {n k : ℕ} (B : ℕ), RationalPolynomial n → (Fin k → RationalPolynomial n) → ℚ →
    MvPolynomial (Fin n) (TestPolynomial n k B)

def equationsType :=
  ∀ {n k : ℕ} (B : ℕ), RationalPolynomial n → (Fin k → RationalPolynomial n) → ℚ →
    Multiset (TestPolynomial n k B)

def nonnegativeTestType :=
  ∀ {n k : ℕ} (B : ℕ), (Fin k → RationalPolynomial n) → Fin k → TestPolynomial n k B

def positiveTestType :=
  ∀ {n : ℕ} (k B : ℕ), RationalPolynomial n → ℚ → ℚ → TestPolynomial n k B

def RealizesType :=
  ∀ {n k : ℕ} {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (B : ℕ),
    RationalPolynomial n → (Fin k → RationalPolynomial n) → ℚ → ℚ → (Variable n k B → R) → Prop

def decodedSquareType :=
  ∀ {n k B : ℕ} {R : Type u} [CommRing R], (Variable n k B → R) →
    Option (Fin k) → Fin (Nat.choose (n + B) n) → MvPolynomial (Fin n) R

/-- The same finite square lists fit a common bound. -/
def squareDegrees_bounded : Prop :=
  ∀ {R : Type*} [CommRing R] {n k : ℕ} {m : Option (Fin k) → ℕ}
    (q : ∀ b, Fin (m b) → MvPolynomial (Fin n) R),
    ∃ B : ℕ, ∀ b j, (q b j).totalDegree ≤ B

def boundedIdentity_iff_exists : Prop :=
  ∀ {R : Type*} [CommRing R] {n k : ℕ} (p : MvPolynomial (Fin n) R)
    (g : Fin k → MvPolynomial (Fin n) R),
    p ∈ GEO13.generatedQuadraticModule g ↔ ∃ B, HasBoundedIdentity p g B

/-- Pointwise decoding gives the exact bound on each squared polynomial. -/
def realizes_iff_decoded : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k B : ℕ}
    (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (l ε : ℚ)
    (z : Variable n k B → R),
    let fR := MvPolynomial.map (Rat.castHom R) f
    let gR := fun i => MvPolynomial.map (Rat.castHom R) (g i)
    let a := z ∘ Sum.inr
    Realizes B f g l ε z ↔
      (∀ b j, (decodedSquare z b j).totalDegree ≤ B) ∧
      SquareIdentity (fR - C (l : R)) gR (decodedSquare z) ∧
      a ∈ GEO13.basicClosedSet gR ∧ MvPolynomial.eval a fR < ((l : R) + (ε : R))

/-- Existential equivalence with arbitrary finite bounded lists of squares.
The finite test itself has only one slot per monomial in each block. -/
def exists_realizes_iff : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n k B : ℕ} (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (l ε : ℚ),
    let fR := MvPolynomial.map (Rat.castHom R) f
    let gR := fun i => MvPolynomial.map (Rat.castHom R) (g i)
    (∃ z : Variable n k B → R, Realizes B f g l ε z) ↔
      HasBoundedIdentity (fR - C (l : R)) gR B ∧
      ∃ a : Fin n → R, a ∈ GEO13.basicClosedSet gR ∧
        MvPolynomial.eval a fR < ((l : R) + (ε : R))

def realized_lower_bound : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k B : ℕ}
    (f : RationalPolynomial n) (g : Fin k → RationalPolynomial n) (l ε : ℚ)
    (z : Variable n k B → R), Realizes B f g l ε z →
    ∀ a ∈ GEO13.basicClosedSet (fun i => MvPolynomial.map (Rat.castHom R) (g i)),
      (l : R) ≤ MvPolynomial.eval a (MvPolynomial.map (Rat.castHom R) f)

end

end Specs.JointGeometry.GEO13_D03_06_Formula
