import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_01
import Mathlib.MeasureTheory.Function.L2Space

open Filter Topology MeasureTheory
namespace Specs.FourVolumeAnalysis.AN09
universe u v

/-- Take the sequences after extraction. The finite measure can in particular
be Lebesgue measure restricted to [0,b]. Weak convergence is tested against
each vector of the real Hilbert space L². -/
def eulerGraphType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α : Type v} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {B : Set (H × H)}, MaximalMonotone B →
    ∀ (z a : ℕ → Lp H 2 μ) (u v : Lp H 2 μ),
    (∀ n, ∀ᵐ t ∂μ, (z n t, a n t) ∈ B) →
    Tendsto z atTop (𝓝 u) →
    (∀ y : Lp H 2 μ, Tendsto (fun n => inner ℝ (a n) y) atTop (𝓝 (inner ℝ v y))) →
    ∀ᵐ t ∂μ, (u t, v t) ∈ B

end Specs.FourVolumeAnalysis.AN09
