import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity

open MeasureTheory TopologicalSpace Filter
open scoped Topology
namespace FourVolumes.AN05.Expected

def domination : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} {u v : Cn n → ℝ} {μ ν : Measure (Cn n)},
    Bornology.IsBounded (Ω : Set (Cn n)) →
    IsMongeAmpere Ω u μ → IsMongeAmpere Ω v ν →
    (∃ C : ℝ, ∀ z ∈ Ω, |u z| ≤ C) →
    (∃ C : ℝ, ∀ z ∈ Ω, |v z| ≤ C) →
    (∀ ζ ∈ frontier (Ω : Set (Cn n)), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[↑Ω] ζ, v z - ε < u z) →
    μ ≤ ν → ∀ z ∈ Ω, v z ≤ u z

def uniqueness : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} {u v : Cn n → ℝ} {μ ν : Measure (Cn n)},
    Bornology.IsBounded (Ω : Set (Cn n)) →
    IsMongeAmpere Ω u μ → IsMongeAmpere Ω v ν →
    (∃ C : ℝ, ∀ z ∈ Ω, |u z| ≤ C) →
    (∃ C : ℝ, ∀ z ∈ Ω, |v z| ≤ C) →
    (∀ ζ ∈ frontier (Ω : Set (Cn n)),
      Tendsto (fun z => u z - v z) (𝓝[↑Ω] ζ) (𝓝 0)) →
    μ = ν → Set.EqOn u v Ω

end FourVolumes.AN05.Expected
