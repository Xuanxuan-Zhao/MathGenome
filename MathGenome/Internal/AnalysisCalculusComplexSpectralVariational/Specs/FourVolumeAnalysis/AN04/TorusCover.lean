import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PositivePeriods
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces

open D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open FourVolumeAnalysis.AN04 P202Specs.Topology Set Metric

namespace Specs.FourVolumeAnalysis.AN04.TorusCover

def sheets : Prop :=
  ∀ a b : ℂ, ∀ d : ℝ, Separation a b d → ∀ z : ℂ, ∀ r : ℝ, 0 < r → r < d / 3 →
    let p := projection a b
    let U := p '' ball z r
    EvenlyCovered p U ∧
      (∀ l ∈ lattice a b, ∃ s : CoveringSheet p U, s.chart.source = ball (z + l) r) ∧
      (lattice a b : Set ℂ).Pairwise (fun l m => Disjoint (ball (z + l) r) (ball (z + m) r)) ∧
      (⋃ l ∈ lattice a b, ball (z + l) r) = p ⁻¹' U

def surface_cover : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    ∃ d : ℝ, Separation a b d ∧ ∃ S : RiemannSurface (Torus a b),
      S.atlas = quotientAtlas a b d ∧ CompactSpace (Torus a b) ∧
      HolomorphicCovering plane S (projection a b)

def correspondence : Prop :=
  ∀ a b : ℂ, ∀ d : ℝ, Separation a b d → ∀ S : RiemannSurface (Torus a b),
    S.atlas = quotientAtlas a b d →
    (∀ F : Torus a b → RiemannSphere, ScalarMeromorphic S F ↔
      Periodic a b (F ∘ projection a b) ∧ ScalarMeromorphicOn univ (F ∘ projection a b)) ∧
    (∀ f : ℂ → RiemannSphere, Periodic a b f → ScalarMeromorphicOn univ f →
      ∃! F : Torus a b → RiemannSphere, ScalarMeromorphic S F ∧ F ∘ projection a b = f)

end Specs.FourVolumeAnalysis.AN04.TorusCover
