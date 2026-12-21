import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHPolynomials
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The terminating BCH law and its polynomial and smooth multiplication. -/

noncomputable section

namespace Specs.GeoEleven.C02.NilpotentProduct

open scoped BigOperators ContDiff
open _root_.Specs.GeoEleven.C02.BCHPolynomials (B)

universe u v

variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

def productType := ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L], ℕ → L → L → L

/-- The sum includes degree zero and the degree of the cutoff. -/
def product (c : ℕ) (X Y : L) : L := ∑ n ∈ Finset.range (c + 1), B n X Y

def product_eq_upstreamExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (c : ℕ) (X Y : L),
    product c X Y = _root_.LieAlgebrasAndRepresentations.NilpotentBCH.product (k := ℝ) c X Y

def vanishingExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (c n : ℕ),
    LieModule.lowerCentralSeries ℝ L L c = ⊥ → c < n → ∀ X Y : L, B n X Y = 0

def cutoffExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (c d : ℕ),
    c ≤ d → LieModule.lowerCentralSeries ℝ L L c = ⊥ →
    ∀ X Y : L, product c X Y = product d X Y

def groupExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] (c : ℕ),
    LieModule.lowerCentralSeries ℝ L L c = ⊥ →
    (∀ X Y Z : L, product c (product c X Y) Z = product c X (product c Y Z)) ∧
    (∀ X : L, product c 0 X = X ∧ product c X 0 = X) ∧
    (∀ X : L, product c (-X) X = 0 ∧ product c X (-X) = 0)

/-- Every output coordinate is a polynomial in the two tuples of input
coordinates, in any finite real basis. -/
def polynomialExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℝ L) (c : ℕ) (i : ι),
    ∃ p : MvPolynomial (ι ⊕ ι) ℝ, ∀ X Y : L,
      MvPolynomial.eval (Sum.elim (fun j => b.repr X j) (fun j => b.repr Y j)) p =
        b.repr (product c X Y) i

/-- The norm on the finite-dimensional real vector space gives its usual
smooth structure. The core supplies a norm for the Lie algebra's own
additive and scalar operations. -/
def smoothExpected : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [Norm L]
    (core : NormedSpace.Core ℝ L) (c : ℕ),
    letI : NormedAddCommGroup L := NormedAddCommGroup.ofCore core
    letI : NormedSpace ℝ L := NormedSpace.ofCore core
    ContDiff ℝ ∞ (fun xy : L × L => product c xy.1 xy.2)

end Specs.GeoEleven.C02.NilpotentProduct
