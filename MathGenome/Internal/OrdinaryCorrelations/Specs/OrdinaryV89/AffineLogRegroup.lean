import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineLogRegroupSpec

/-- Regrouping a fixed logarithmic window by the shifted ceiling index. -/
def affineLogRegroupStatement : Prop :=
  ∀ (A : ArithmeticSequence), OneBounded A →
    ∀ (d m j : ℕ), 0 < d → 0 < m → ∀ R : ℝ, 2 ≤ R →
      Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, A (⌈(n : ℝ) / (d : ℝ)⌉₊ + j * m) / (n : ℂ)) -
        (∑ u ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊R * x / (d : ℝ)⌋₊, A u / (u : ℂ)))
        atTop (𝓝 0)

/-- The normalized harmonic mass of a fixed logarithmic window. -/
def harmonicWindowStatement : Prop :=
  ∀ R : ℝ, 2 ≤ R →
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, (n : ℝ)⁻¹) / log R) atTop (𝓝 1)

end OrdinaryV89.AffineLogRegroupSpec
