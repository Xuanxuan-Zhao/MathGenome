import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_03
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter
open scoped Topology

namespace JointGeometry.Nash.SmoothPositive

open OrderedRing (Term)

/-- A fixed parenthesization of polynomial minima and maxima.
The Boolean is true for maximum and false for minimum. -/
inductive Expression (n : ℕ) where
  | polynomial : Term ℝ n → Expression n
  | combine : Bool → Expression n → Expression n → Expression n

noncomputable def Expression.hard {n : ℕ} (x : Euclidean n) : Expression n → ℝ
  | .polynomial p => p.eval id (coordinates n x)
  | .combine true a b => max (a.hard x) (b.hard x)
  | .combine false a b => min (a.hard x) (b.hard x)

noncomputable def Expression.smooth {n : ℕ} (x : Euclidean n) (t : ℝ) :
    Expression n → ℝ
  | .polynomial p => p.eval id (coordinates n x)
  | .combine upper a b =>
      let u := a.smooth x t
      let v := b.smooth x t
      (u + v + (if upper then 1 else -1) * Real.sqrt ((u - v)^2 + t^2)) / 2

/-- Use the first entry as the final operand of the fold.
The empty inner list represents the strict test on the constant 1. -/
def Expression.ofPieces {n : ℕ} (pieces : List (List (Term ℝ n))) : Expression n :=
  let basic : List (Term ℝ n) → Expression n
    | [] => .polynomial (.const 1)
    | p :: ps => ps.foldr (fun q e => .combine false (.polynomial q) e) (.polynomial p)
  match pieces with
  | [] => .polynomial (.const 0)
  | p :: ps => ps.foldr (fun q e => .combine true (basic q) e) (basic p)

def strictOpen {n : ℕ} (pieces : List (List (Term ℝ n))) : Set (Euclidean n) :=
  {x | ∃ ps ∈ pieces, ∀ p ∈ ps, 0 < p.eval id (coordinates n x)}

end JointGeometry.Nash.SmoothPositive

namespace Specs.GEO13_SmoothPositive

open JointGeometry.Nash JointGeometry.Nash.SmoothPositive
open JointGeometry.OrderedRing (Term)

def SmoothApproximation : Prop :=
  ∀ {n : ℕ} (e : Expression n),
    Continuous (fun z : Euclidean n × ℝ => e.smooth z.1 z.2) ∧
    AnalyticOnNhd ℝ (fun z : Euclidean n × ℝ => e.smooth z.1 z.2) {z | 0 < z.2} ∧
    (∀ x, e.smooth x 0 = e.hard x) ∧
    ∃ b : ℝ, 0 ≤ b ∧
      (∀ x t, 0 < t → |deriv (fun s => e.smooth x s) t| ≤ b) ∧
      (∀ x t, 0 ≤ t → |e.smooth x t - e.hard x| ≤ b * t) ∧
      ∀ c : ℝ, b < c → ∀ x,
        StrictAntiOn (fun t => e.smooth x t - c * t) (Ici 0) ∧
        Tendsto (fun t => e.smooth x t - c * t) atTop atBot

def PositiveNash : Prop :=
  ∀ {n : ℕ} (pieces : List (List (Term ℝ n))),
    let U := strictOpen pieces
    let e := Expression.ofPieces pieces
    (∀ x, x ∈ U ↔ 0 < e.hard x) ∧
    ∃ b : ℝ, 0 ≤ b ∧
      (∀ x t, 0 < t → |deriv (fun s => e.smooth x s) t| ≤ b) ∧
      ∀ c : ℝ, b < c → ∃ f : U → ℝ,
        IsNashFunction f ∧
        (∀ (x : U) (t : ℝ), 0 < t ∧ e.smooth x.val t = c * t ↔ t = f x) ∧
        (∀ x : U, e.hard x.val / (c + b) ≤ f x ∧ f x ≤ e.hard x.val / (c - b)) ∧
        ∀ z ∈ frontier U, Tendsto f (comap (Subtype.val : U → Euclidean n) (𝓝 z)) (𝓝 0)

end Specs.GEO13_SmoothPositive
