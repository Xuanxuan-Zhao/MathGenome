import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.ACEscape
universe u

/-- Either finite endpoint, including an endpoint already in the interval.
The graph sequence need not be monotone. -/
def extendAtType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ} {z : E},
    LocalCaratheodory U f → ACSolution U f I x →
    (b ∈ upperBounds I ∨ b ∈ lowerBounds I) → (b, z) ∈ U →
    ∀ t : ℕ → ℝ, (∀ n, t n ∈ I) → Tendsto t atTop (𝓝 b) →
    Tendsto (fun n => x (t n)) atTop (𝓝 z) →
    ∃ J y, ACIVP U f J y b z ∧ ExtendsCurve I x J y ∧ J ∈ 𝓝 b

end FourVolumes.EQ02.ACEscape
