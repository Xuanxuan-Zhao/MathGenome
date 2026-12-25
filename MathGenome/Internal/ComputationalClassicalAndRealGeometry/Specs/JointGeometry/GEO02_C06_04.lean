import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06

namespace Specs.JointGeometry.GEO02_C06_04

open Polynomial
open _root_.JointGeometry.Specs (RealAlgebraic IsCompleteIsolation)
open Specs.JointGeometry.GEO02_C05_06_Compare

/-- A finite coefficient list in increasing order of exponent. -/
noncomputable def fromCoefficients {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: as => C a + X * fromCoefficients as

/-- Coefficient codes represent the input polynomial coefficient by coefficient. -/
def RepresentsPolynomial (ctx : RationalContext rationalSubfield)
    (input : List (RawCode ctx)) (p : RealAlgebraic[X]) : Prop :=
  ∃ as : List RealAlgebraic, List.Forall₂ (Represents ctx) input as ∧
    fromCoefficients as = p

noncomputable def realPolynomial (p : RealAlgebraic[X]) : ℝ[X] :=
  p.map (algebraicClosure ℚ ℝ).toSubfield.subtype

/-- Take the first lower endpoint and every upper endpoint. Each of these
is strictly in the indicated sector, even when two isolators touch. -/
def samples {ctx : RationalContext rationalSubfield} : List (RawCode ctx) → List ℚ
  | [] => [0]
  | a :: as => a.interval.1 :: (a :: as).map (fun c => c.interval.2)

/-- The samples run from left to right, with one point in every sector. -/
def SamplesSectors (roots : List ℝ) (qs : List ℚ) : Prop :=
  qs.length = roots.length + 1 ∧
    (roots = [] → qs = [0]) ∧
    ∀ (i : ℕ) (hi : i < roots.length),
      (qs[i]! : ℝ) < roots[i] ∧
        roots[i] < (qs[i+1]! : ℝ)

/-- The computation takes finite coefficient codes. Validity and nonvanishing
specify its domain. The returned codes carry rational isolators for the input
polynomial as well as specifying each root exactly. -/
structure RootProcedure (ctx : RationalContext rationalSubfield) where
  run : ∀ (input : List (RawCode ctx)),
    (∀ c ∈ input, CodeValid ctx c) →
    (∀ p, RepresentsPolynomial ctx input p → p ≠ 0) →
    { L : List (RawCode ctx) //
      (∀ c ∈ L, CodeValid ctx c) ∧
      ∀ p, RepresentsPolynomial ctx input p →
        IsCompleteIsolation (realPolynomial p) (L.map RawCode.interval) ∧
        ∃ roots : List RealAlgebraic, List.Forall₂ (Represents ctx) L roots ∧
          (roots.map (fun x : RealAlgebraic => (x : ℝ))).Pairwise (· < ·) ∧
          (∀ x : ℝ, (realPolynomial p).eval x = 0 ↔ x ∈ roots.map (fun y : RealAlgebraic => (y : ℝ))) ∧
          SamplesSectors (roots.map (fun x : RealAlgebraic => (x : ℝ))) (samples L) }

def IsolationAndSamples : Prop :=
  ∃ ctx : RationalContext rationalSubfield, Nonempty (RootProcedure ctx) ∧
    ∀ p : RealAlgebraic[X], ∃ input : List (RawCode ctx),
      (∀ c ∈ input, CodeValid ctx c) ∧ RepresentsPolynomial ctx input p

end Specs.JointGeometry.GEO02_C06_04
