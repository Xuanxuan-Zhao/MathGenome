import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.PotentialBound

open MeasureTheory Metric Filter Topology
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

def smooth_disk_density : Prop :=
  ∀ (h : ℂ → ℂ) (a : ℂ) (r : ℝ), MemLp h 2 volume →
    (∀ᵐ z ∂volume, z ∉ closedBall a r → h z = 0) →
    ∃ (R : ℝ) (g : ℕ → ℂ → ℂ), r < R ∧ 0 < R ∧
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) ∧
        tsupport (g n) ⊆ closedBall a R) ∧
      Tendsto (fun n => eLpNorm (g n - h) 2 volume) atTop (𝓝 0)

def potential_limit : Prop :=
  ∀ (h : ℂ → ℂ) (g : ℕ → ℂ → ℂ) (a : ℂ) (r : ℝ),
    MemLp h 2 volume → (∀ n, MemLp (g n) 2 volume) →
    (∀ᵐ z ∂volume, z ∉ closedBall a r → h z = 0) →
    (∀ n, ∀ᵐ z ∂volume, z ∉ closedBall a r → g n z = 0) →
    Tendsto (fun n => eLpNorm (g n - h) 2 volume) atTop (𝓝 0) →
    ∀ (b : ℂ) (s : ℝ), Tendsto (fun n =>
      eLpNorm (cauchyPotential (g n) - cauchyPotential h) 2
        (volume.restrict (closedBall b s))) atTop (𝓝 0)

def weak_derivative_limit : Prop :=
  ∀ (D : (ℂ → ℂ) → ℂ → ℂ), D = dbar ∨ D = wirtinger →
    ∀ (f g : ℂ → ℂ) (u v : ℕ → ℂ → ℂ),
      LocallyL2On Set.univ f → LocallyL2On Set.univ g →
      (∀ n, LocallyL2On Set.univ (u n)) → (∀ n, LocallyL2On Set.univ (v n)) →
      (∀ (b : ℂ) (s : ℝ), Tendsto (fun n =>
        eLpNorm (u n - f) 2 (volume.restrict (closedBall b s))) atTop (𝓝 0)) →
      (∀ (b : ℂ) (s : ℝ), Tendsto (fun n =>
        eLpNorm (v n - g) 2 (volume.restrict (closedBall b s))) atTop (𝓝 0)) →
      (∀ n, EqOnPlaneTests Set.univ (planePairing Set.univ (v n))
        (testDerivative D (planePairing Set.univ (u n)))) →
      EqOnPlaneTests Set.univ (planePairing Set.univ g)
        (testDerivative D (planePairing Set.univ f))

end FourVolumeAnalysis.AN04.Expected
