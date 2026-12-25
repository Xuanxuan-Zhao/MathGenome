import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_IndexDefs
import Mathlib.Algebra.Polynomial.Taylor

namespace Specs.JointGeometry.GEO02_C06_01_Sides

open Filter Polynomial
open scoped Topology
open Specs.JointGeometry.GEO02_IndexDefs

/-- An eventual pointwise sign determines the sign used by the index definitions. -/
def EventualSignOfPointwiseSign : Prop :=
  ∀ (p : ℝ[X]) (l : Filter ℝ) [l.NeBot] (s : SignType),
    (∀ᶠ x in l, SignType.sign (p.eval x) = s) → eventualSign p l = s

/-- The order of vanishing is the first nonzero Taylor index, and its coefficient
determines the two pointwise signs through the parity of that index. -/
def FiniteSigns : Prop :=
  ∀ (p : ℝ[X]) (r : ℝ), p ≠ 0 →
    let m := p.rootMultiplicity r
    let c := (p.taylor r).coeff m
    (∀ k < m, (p.taylor r).coeff k = 0) ∧ c ≠ 0 ∧
      (∀ᶠ x in 𝓝[>] r, SignType.sign (p.eval x) = SignType.sign c) ∧
      (∀ᶠ x in 𝓝[<] r, SignType.sign (p.eval x) = SignType.sign (c * (-1 : ℝ) ^ m))

/-- On both tails the leading term determines the pointwise sign. -/
def InfiniteSigns : Prop :=
  ∀ (p : ℝ[X]), p ≠ 0 →
    (∀ᶠ x in atTop, SignType.sign (p.eval x) = SignType.sign p.leadingCoeff) ∧
    (∀ᶠ x in atBot, SignType.sign (p.eval x) =
      SignType.sign (p.leadingCoeff * (-1 : ℝ) ^ p.natDegree))

/-- A quotient has a genuine pole precisely when the numerator is nonzero and
has smaller vanishing order than the denominator. At a pole the infinity sign
on either side is the product of the signs of the two polynomials on that side. -/
def QuotientInfinitySign : Prop :=
  ∀ (A B : ℝ[X]) (r : ℝ) (right : Bool), B ≠ 0 →
    let l := endpointFilter right (r : EReal)
    infinitySign A B l =
      if A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r then
        ((eventualSign A l * eventualSign B l : SignType) : ℤ)
      else 0

/-- Both sides diverge at a genuine pole. A nonzero infinity sign on either
side detects precisely the strict inequality of vanishing orders. -/
def QuotientPoleIff : Prop :=
  ∀ (A B : ℝ[X]) (r : ℝ) (right : Bool), B ≠ 0 →
    (infinitySign A B (endpointFilter right (r : EReal)) ≠ 0 ↔
      A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r)

/-- In the absence of a pole the two sides approach a common finite value. -/
def QuotientFiniteLimit : Prop :=
  ∀ (A B : ℝ[X]) (r : ℝ), B ≠ 0 →
    (A = 0 ∨ B.rootMultiplicity r ≤ A.rootMultiplicity r) →
    ∃ c : ℝ, Tendsto (fun x => A.eval x / B.eval x) (𝓝[>] r) (𝓝 c) ∧
      Tendsto (fun x => A.eval x / B.eval x) (𝓝[<] r) (𝓝 c)

def LocalIndexAddPolynomial : Prop :=
  ∀ (A B Q : ℝ[X]) (r : ℝ), B ≠ 0 →
    localIndex (A + Q * B) B r = localIndex A B r

def LocalIndexCancel : Prop :=
  ∀ (A B D : ℝ[X]) (r : ℝ), B ≠ 0 → D ≠ 0 →
    localIndex (D * A) (D * B) r = localIndex A B r

def LocalIndexRemainder : Prop :=
  ∀ (A B : ℝ[X]) (r : ℝ), B ≠ 0 → localIndex (A % B) B r = localIndex A B r

end Specs.JointGeometry.GEO02_C06_01_Sides
