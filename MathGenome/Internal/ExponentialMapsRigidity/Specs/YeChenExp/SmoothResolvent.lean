import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Resolvent

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Specs.YeChenExp.SmoothResolvent

open Beurling (L2)
open WeakData (HasWeakPartialOn)

/-- A chain of (L^2) weak partial derivatives, in the order of the directions listed. -/
def WeakDerivativeChain : List ℂ → L2 → Prop
  | [], _ => True
  | d :: ds, u => ∃ v : L2,
      HasWeakPartialOn Set.univ d (u : ℂ → ℂ) (v : ℂ → ℂ) ∧ WeakDerivativeChain ds v

/-- The solution has iterated weak derivatives of every order. The directions may
be arbitrary real directions in the plane, including the two Cartesian directions. -/
def all_orders_type : Prop :=
  ∀ (b β : ℂ → ℂ) (k : ℝ),
    ContDiff ℝ ∞ b → HasCompactSupport b →
    ContDiff ℝ ∞ β → HasCompactSupport β →
    Resolvent.coefficientNorm β ≤ k → k < 1 →
    ∀ u : L2, Resolvent.Solves b β u →
      ∀ directions : List ℂ, WeakDerivativeChain directions u

/-- The square-integrable solution has a smooth representative supported in the
union of the supports of the two data functions. -/
def smooth_type : Prop :=
  ∀ (b β : ℂ → ℂ) (k : ℝ),
    ContDiff ℝ ∞ b → HasCompactSupport b →
    ContDiff ℝ ∞ β → HasCompactSupport β →
    Resolvent.coefficientNorm β ≤ k → k < 1 →
    ∀ u : L2, Resolvent.Solves b β u →
      ∃ v : ℂ → ℂ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        tsupport v ⊆ tsupport b ∪ tsupport β ∧
        (∀ᵐ z ∂Base.planeArea, v z = u z)

end Specs.YeChenExp.SmoothResolvent
