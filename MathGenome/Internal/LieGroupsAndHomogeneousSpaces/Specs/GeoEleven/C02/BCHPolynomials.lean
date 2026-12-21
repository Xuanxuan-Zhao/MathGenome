import Mathlib.Basic.Real.Basic
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.NilpotentBCH

/-! The universal homogeneous BCH polynomials for C02.05 and C02.08. -/

noncomputable section

namespace Specs.GeoEleven.C02.BCHPolynomials

open _root_.LieAlgebrasAndRepresentations
open _root_.LieAlgebrasAndRepresentations.NilpotentBCH

universe u v

def polynomialType := ℕ → Polynomial ℝ (FormalBCH.Two ℝ)

/-- The finite bracket expression for each coefficient of the formal BCH series. -/
def polynomial (n : ℕ) : Polynomial ℝ (FormalBCH.Two ℝ) :=
  coefficientPolynomial ℝ n

def BType := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L], ℕ → L → L → L

/-- The degree-`n` BCH polynomial evaluated with the two generators sent to
`X` and `Y`. -/
def B {L : Type u} [LieRing L] [LieAlgebra ℝ L] (n : ℕ) (X Y : L) : L :=
  (polynomial n).eval (inputMap X Y)

def homogeneousExpected : Prop :=
  ∀ n : ℕ, (polynomial n).Homogeneous n

attribute [local instance 100] LieRing.ofAssociativeRing

def tensorExpected : Prop :=
  ∀ n : ℕ, (polynomial n).eval (TensorAlgebra.ι ℝ) =
    PowerSeries.coeff n (FormalBCH.universalBCH ℝ).val

def zeroExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (X Y : L), B 0 X Y = 0

def mapExpected : Prop :=
  ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (F : L →ₗ⁅ℝ⁆ M) (n : ℕ) (X Y : L),
    F (B n X Y) = B n (F X) (F Y)

end Specs.GeoEleven.C02.BCHPolynomials
