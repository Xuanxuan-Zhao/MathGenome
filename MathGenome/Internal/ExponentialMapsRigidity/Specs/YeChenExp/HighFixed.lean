import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

open Set

namespace Specs.YeChenExp.HighFixed

abbrev highFixedBand_type := ℤ → Set ℂ

def highFixedBand : highFixedBand_type := fun k =>
  {z | 1 ≤ z.re ∧ |z.im - 2 * Real.pi * (k : ℝ)| ≤ 2 * Real.pi}

abbrev highFixedBranch_type := ℂ → ℤ → ℂ → ℂ

/-- The principal logarithm on the right half-plane, shifted by the parameter
logarithm and the integer period (2πik). -/
def highFixedBranch : highFixedBranch_type := fun c k z =>
  Complex.log z - Complex.log c + (k : ℂ) * (2 * Real.pi * Complex.I)

def highFixedBand_closed_convex_type : Prop :=
  ∀ k : ℤ, IsClosed (highFixedBand k) ∧ Convex ℝ (highFixedBand k)

def high_fixed_points_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∃ K : ℤ, 2 ≤ K ∧ ∀ k : ℤ, K ≤ k →
    let b := 2 * Real.pi * ((k : ℝ) - 1)
    let Q := highFixedBand k
    let L := highFixedBranch c k
    (∀ z ∈ Q, Exp.f c (L z) = z ∧
      Real.log (b / ‖c‖) ≤ (L z).re ∧
      |(L z).im - 2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi / 2 ∧
      ‖deriv L z‖ ≤ 1 / b) ∧
    1 / b < 1 / 2 ∧ MapsTo L Q Q ∧ LipschitzOnWith (1 / b).toNNReal L Q ∧
    ∃ p ∈ Q, L p = p ∧ Exp.f c p = p ∧ p.im ≠ 0 ∧
      Exp.multiplier c 1 p = p ∧ Exp.Repelling c 1 p

end Specs.YeChenExp.HighFixed
