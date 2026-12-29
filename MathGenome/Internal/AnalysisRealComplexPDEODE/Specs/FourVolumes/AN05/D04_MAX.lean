import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity

open MeasureTheory TopologicalSpace
namespace FourVolumes.AN05.Expected

/-- Proposition 10.8, with MA expressed by its graph. The strict sets
are taken inside the domain, since the potentials are ambient functions. -/
def strictMaxLocality : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} {u v : Cn n → ℝ} {μ ν σ : Measure (Cn n)},
    IsMongeAmpere Ω u μ → IsMongeAmpere Ω v ν →
    IsMongeAmpere Ω (fun z => max (u z) (v z)) σ →
    σ.restrict {z | z ∈ Ω ∧ u z < v z} = ν.restrict {z | z ∈ Ω ∧ u z < v z} ∧
    σ.restrict {z | z ∈ Ω ∧ v z < u z} = μ.restrict {z | z ∈ Ω ∧ v z < u z}

end FourVolumes.AN05.Expected
