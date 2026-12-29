import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_ALTERNATION

namespace JointExpansions.AN13.Expected
open Polynomial
open Specs.JointExpansions.AN13

def longestIntervalAlternant : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ e : C(Set.Icc a b, ℝ), 0 < ‖e‖ →
    ∃ L, IsGreatest {k | HasIntervalAlternant e k} L

def walshThreshold : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {r : C(Set.Icc a b, ℝ)} {p q : ℝ[X]} {m n : ℕ},
    ReducedRatio m n r p q → p ≠ 0 →
    m + n - rationalDefect m n r + 2 =
      p.natDegree + q.natDegree + 2 + max (m - p.natDegree) (n - q.natDegree)

def walshSquare : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (f r : C(Set.Icc a b, ℝ)) {p q : ℝ[X]},
    ReducedRatio p.natDegree q.natDegree r p q → p ≠ 0 → 0 < ‖f - r‖ →
    (∃ m n, IsBest f (rationalClass a b m n) r) →
    ∃ s : ℕ, IsGreatest {k | HasIntervalAlternant (f - r) k}
      (p.natDegree + q.natDegree + 2 + s) ∧
      ∀ m n, IsBest f (rationalClass a b m n) r ↔
        (p.natDegree ≤ m ∧ m ≤ p.natDegree + s) ∧
        (q.natDegree ≤ n ∧ n ≤ q.natDegree + s)

def walshExact : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (f : C(Set.Icc a b, ℝ)) {p q : ℝ[X]},
    ReducedRatio p.natDegree q.natDegree f p q → p ≠ 0 →
    ∀ m n, Metric.infDist f (rationalClass a b m n) = 0 ↔
      p.natDegree ≤ m ∧ q.natDegree ≤ n

def walshZero : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ f : C(Set.Icc a b, ℝ), 0 < ‖f‖ →
    ∀ m n, IsBest f (rationalClass a b m n) 0 ↔ HasIntervalAlternant f (m + 2)

end JointExpansions.AN13.Expected
