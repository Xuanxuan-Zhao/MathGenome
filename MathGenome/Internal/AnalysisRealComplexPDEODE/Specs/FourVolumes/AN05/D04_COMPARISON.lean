import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity

open MeasureTheory TopologicalSpace Filter
open scoped Topology
namespace FourVolumes.AN05.Expected

/-- Bounded comparison (10.9). The boundary liminf is expressed by eventual
strict lower bounds. Both masses take values in the extended nonnegative reals. -/
def boundedComparison : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} {u v : Cn n → ℝ} {μ ν : Measure (Cn n)},
    Bornology.IsBounded (Ω : Set (Cn n)) →
    IsMongeAmpere Ω u μ → IsMongeAmpere Ω v ν →
    (∃ C : ℝ, ∀ z ∈ Ω, |u z| ≤ C) →
    (∃ C : ℝ, ∀ z ∈ Ω, |v z| ≤ C) →
    (∀ ζ ∈ frontier (Ω : Set (Cn n)), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[↑Ω] ζ, v z - ε < u z) →
    ν {z | z ∈ Ω ∧ u z < v z} ≤ μ {z | z ∈ Ω ∧ u z < v z}

end FourVolumes.AN05.Expected
