import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BochnerPath

open Filter Topology MeasureTheory Set
namespace Specs.FourVolumeAnalysis.AN09
universe u

def StrongSolution {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : Set (H × H)) (x : H) (b : ℝ) (u : ℝ → H) : Prop :=
  u 0 = x ∧ AbsolutelyContinuousOnInterval u 0 b ∧
  ∃ d : ℝ → H, IntegrableOn d (Icc 0 b) ∧
    (∀ t ∈ Icc 0 b, u t = x + ∫ s in (0:ℝ)..t, d s) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 b), HasDerivAt u (d t) t ∧
      u t ∈ graphDomain B ∧ -d t ∈ graphValue B (u t)

/-- Identify the generated semigroup on its whole domain by the exponential formula. -/
def strongSolutionsType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B →
  ∃ S : ℝ → H → H,
    (∀ x ∈ closure (graphDomain B), ∀ t ≥ 0,
      Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (S t x))) ∧
    ∀ x ∈ graphDomain B, ∀ b ≥ 0,
      StrongSolution B x b (fun t => S t x) ∧
      ∀ u, StrongSolution B x b u → EqOn u (fun t => S t x) (Icc 0 b)

end Specs.FourVolumeAnalysis.AN09
