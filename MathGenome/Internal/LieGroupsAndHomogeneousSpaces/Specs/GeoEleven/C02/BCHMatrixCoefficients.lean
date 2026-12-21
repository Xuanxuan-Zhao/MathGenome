import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHPolynomials
import Mathlib.Data.Matrix.Mul

/-! The formal matrix identities used for GEO-11 C02.05 and D01.12.
The power series variable records total degree in the two matrix inputs. -/

noncomputable section

namespace Specs.GeoEleven.C02.BCHMatrixCoefficients

universe u

open Finset
open scoped Nat

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def expLinearType := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
  Matrix ι ι ℝ → PowerSeries (Matrix ι ι ℝ)

/-- The formal exponential of `tA`. -/
def expLinear (A : Matrix ι ι ℝ) : PowerSeries (Matrix ι ι ℝ) :=
  PowerSeries.mk fun n => (n.factorial : ℝ)⁻¹ • A ^ n

def UType := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
  Matrix ι ι ℝ → Matrix ι ι ℝ → PowerSeries (Matrix ι ι ℝ)

/-- The positive-degree part of the product of formal exponentials. -/
def U (A B : Matrix ι ι ℝ) : PowerSeries (Matrix ι ι ℝ) :=
  expLinear A * expLinear B - 1

def formalExpType := ∀ {ι : Type u} [Fintype ι] [DecidableEq ι],
  PowerSeries (Matrix ι ι ℝ) → PowerSeries (Matrix ι ι ℝ)

/-- Formal exponential by finite coefficient sums, on series with zero constant term. -/
def formalExp (p : PowerSeries (Matrix ι ι ℝ)) : PowerSeries (Matrix ι ι ℝ) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • PowerSeries.coeff n (p ^ k)

def coeffUExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (n : ℕ),
    PowerSeries.coeff n (U A B) =
      if n = 0 then 0 else
        ∑ ij ∈ Finset.antidiagonal n,
          ((ij.1.factorial : ℝ)⁻¹ * (ij.2.factorial : ℝ)⁻¹) • (A ^ ij.1 * B ^ ij.2)

def coeffBCHExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) (n : ℕ),
    BCHPolynomials.B n A B =
      ∑ k ∈ Icc 1 n, ((-1 : ℝ) ^ (k + 1) / (k : ℝ)) • PowerSeries.coeff n (U A B ^ k)

def expBCHExpected : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ),
    formalExp (PowerSeries.mk fun n => BCHPolynomials.B n A B) = 1 + U A B

end Specs.GeoEleven.C02.BCHMatrixCoefficients
