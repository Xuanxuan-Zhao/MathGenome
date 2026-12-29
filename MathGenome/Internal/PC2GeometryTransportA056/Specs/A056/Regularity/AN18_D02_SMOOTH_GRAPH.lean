import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryGraphEquation

open scoped NNReal ContDiff
namespace A056.StationaryGraph

/-- Proposition 8.10 in graph coordinates, with the minimal graph equation
and interior regularity at each finite order. -/
def smoothGraphSpec : Prop :=
  ∀ {m : ℕ} (D : Disk m) (u : E m → ℝ) (σ : ℝ≥0),
    0 < σ → D.LocalHolder 1 σ u → StationaryUnit D u →
    WeakEquation D u ∧
    (∀ k : ℕ, ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ < 1 ∧ D.LocalHolder (k + 1) ρ u) ∧
    ContDiffOn ℝ ∞ u D.domain

end A056.StationaryGraph
