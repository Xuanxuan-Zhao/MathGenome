import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Comparison
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Specs.JointGeometry.GEO13_C06_05

open Set GEO13_OMin GEO13_Comparison

universe u v w

/-- The lower comparison on the full interval of positive thresholds. -/
def lowerComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m : ℕ} {A : Set (Fin m → F)} {f g : A → F},
      ComparisonHypotheses E f g →
      ∃ b : A, (∀ x : A, |g x| ≤ |g b|) ∧
        ∃ a : F → F,
          Definable E {z : Fin 2 → F | z 0 ∈ Ioc 0 |g b| ∧ a (z 0) = z 1} ∧
          (∀ r ∈ Ioc 0 |g b|, 0 < a r) ∧
          ∀ x : A, g x ≠ 0 → a |g x| ≤ |f x|

abbrev powerComparisonStatement : Prop :=
  GEO13_Comparison.powerComparisonStatement.{u,v,w}

/-- The ordinary real field is real closed. An odd-degree polynomial with no roots
would have conflicting signs at zero by the two eventual-sign rules. -/
theorem realIsRealClosed : IsRealClosed ℝ := by
  apply IsRealClosed.of_linearOrderedField (fun hx => Real.isSquare_iff.mpr hx)
  intro p hp
  classical
  by_contra! h
  have hleft (q : Polynomial ℝ) (hq : Odd q.natDegree) (hc : 0 ≤ q.leadingCoeff)
      (hn : ∀ x, ¬ q.IsRoot x) : False := by
    have hpos := q.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (hn y hy).elim) hc
    have hneg := q.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (hn y hy).elim) hc
    rw [Int.negOnePow_odd _ ((by exact_mod_cast hq))] at hneg
    simp at hneg
    exact (not_lt_of_ge hpos.le) hneg
  rcases le_total 0 p.leadingCoeff with hc | hc
  · exact hleft p hp hc h
  · refine hleft (-p) (by simpa using hp) (by simpa using hc) ?_
    intro x hx
    exact h x (by simpa [Polynomial.IsRoot] using hx)

attribute [local instance] realIsRealClosed

/-- The closed unit interval in one ambient coordinate. -/
abbrev coordinateUnitInterval : Set (Fin 1 → ℝ) :=
  {x | x 0 ∈ Icc (0 : ℝ) 1}

noncomputable def flatExponential (x : coordinateUnitInterval) : ℝ :=
  if x.val 0 = 0 then 0 else Real.exp (-1 / x.val 0)

def intervalCoordinate (x : coordinateUnitInterval) : ℝ := x.val 0

/-- In every o-minimal expansion defining real exponential, these two functions
satisfy the hypotheses of comparison and violate every power estimate. -/
def exponentialCounterexampleStatement : Prop :=
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    Definable E {z : Fin 2 → ℝ | Real.exp (z 0) = z 1} →
    ComparisonHypotheses E flatExponential intervalCoordinate ∧
      ∀ (N : ℕ) (C : ℝ), ∃ x : coordinateUnitInterval,
        C * |flatExponential x| < |intervalCoordinate x| ^ N

end Specs.JointGeometry.GEO13_C06_05
