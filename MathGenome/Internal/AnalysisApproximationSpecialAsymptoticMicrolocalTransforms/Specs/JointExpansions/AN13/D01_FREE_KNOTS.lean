import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.OpenPos

open Set MeasureTheory
namespace JointExpansions.FreeKnots

/-- A partition with budget n. Each split assigns the knot to the right.
The last interval includes the right endpoint. -/
inductive Steps : ℕ → ℝ → ℝ → (ℝ → ℝ) → Prop
  | single {n : ℕ} {a b c : ℝ} {g : ℝ → ℝ} (hn : 1 ≤ n) (hab : a < b)
      (h : ∀ x ∈ Icc a b, g x = c) : Steps n a b g
  | split {n : ℕ} {a t b c : ℝ} {g k : ℝ → ℝ} (hat : a < t) (htb : t < b)
      (left : ∀ x ∈ Ico a t, g x = c) (right : EqOn g k (Icc t b))
      (tail : Steps n t b k) : Steps (n+1) a b g

def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 1 →
      ∃ g, Steps n 0 1 g ∧ ∀ x ∈ Icc (0 : ℝ) 1,
        |f x - g x| ≤ (∫ t in (0 : ℝ)..1, |deriv f t|) / (2*n)) ∧
    (∃ g, Steps n 0 1 g ∧ ∀ x ∈ Icc (0 : ℝ) 1, |x - g x| ≤ 1 / (2*n)) ∧
    (∀ g, Steps n 0 1 g → ∀ r : ℝ,
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |x - g x| ≤ r) → 1 / (2*n) ≤ r)
end JointExpansions.FreeKnots
