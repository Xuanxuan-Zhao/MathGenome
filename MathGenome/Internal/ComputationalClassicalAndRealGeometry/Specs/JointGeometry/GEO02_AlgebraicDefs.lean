import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure

namespace JointGeometry.Specs

open Polynomial

/-- The subfield of the reals consisting of elements algebraic over the rationals. -/
abbrev RealAlgebraic : Type := ↥(algebraicClosure ℚ ℝ)

instance realAlgebraicIsStrictOrderedRing : IsStrictOrderedRing RealAlgebraic :=
  (algebraicClosure ℚ ℝ).toSubfield.toIsStrictOrderedRing

/-- The open interval with rational endpoints contains one distinct real root,
and neither endpoint is a root. -/
def IsolatesRoot (p : Polynomial ℝ) (a b : ℚ) : Prop :=
  a < b ∧ p.eval (a : ℝ) ≠ 0 ∧ p.eval (b : ℝ) ≠ 0 ∧
    ∃! x : ℝ, (a : ℝ) < x ∧ x < (b : ℝ) ∧ p.eval x = 0

/-- A rational polynomial and endpoints encoding a single real root. -/
structure AlgebraicCode where
  polynomial : Polynomial ℚ
  lower : ℚ
  upper : ℚ
  squarefree : Squarefree polynomial
  positive_degree : 0 < polynomial.natDegree
  isolates : IsolatesRoot (polynomial.map (algebraMap ℚ ℝ)) lower upper

/-- A code denotes the algebraic number whose real value is its isolated root. -/
def Denotes (code : AlgebraicCode) (x : RealAlgebraic) : Prop :=
  (code.lower : ℝ) < (x : ℝ) ∧ (x : ℝ) < (code.upper : ℝ) ∧
    code.polynomial.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0

/-- One open isolator per distinct real root, in increasing order. Consecutive
open intervals may share a nonroot endpoint. -/
def IsCompleteIsolation (p : Polynomial ℝ) (intervals : List (ℚ × ℚ)) : Prop :=
  p ≠ 0 ∧
    (∀ I ∈ intervals, IsolatesRoot p I.1 I.2) ∧
    intervals.Pairwise (fun I J => I.2 ≤ J.1) ∧
    ∀ x : ℝ, p.eval x = 0 → ∃ I ∈ intervals, (I.1 : ℝ) < x ∧ x < (I.2 : ℝ)

def RealAlgebraicType := Type
def IsolatesRootType := Polynomial ℝ → ℚ → ℚ → Prop
def AlgebraicCodeType := Type
def AlgebraicCodeValue : Type := AlgebraicCode
def DenotesType := AlgebraicCode → RealAlgebraic → Prop
def IsCompleteIsolationType := Polynomial ℝ → List (ℚ × ℚ) → Prop

def ExistsUniqueDenotes : Prop :=
  ∀ code : AlgebraicCode, ∃! x : RealAlgebraic, Denotes code x

end JointGeometry.Specs
