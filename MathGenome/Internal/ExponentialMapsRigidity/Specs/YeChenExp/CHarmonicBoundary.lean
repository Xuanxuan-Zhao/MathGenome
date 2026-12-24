import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MeasureLimit
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage

noncomputable section

open Set Filter MeasureTheory D12Complex
open scoped Topology ContDiff Laplacian

namespace Specs.YeChenExp.CHarmonicBoundary

/-- Normalized angular measure of a single turn. -/
def angularProbability : ProbabilityMeasure ℝ :=
  FiniteMeasure.normalize
    (⟨volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), inferInstance⟩ : FiniteMeasure ℝ)

abbrev riemannCircleMeasure_type := (ℂ → ℂ) → ℝ → ProbabilityMeasure ℂ

/-- Uniform angular measure on a circle of radius `r`, pushed forward by the
Riemann map. In applications the radius lies strictly between zero and one. -/
def riemannCircleMeasure : riemannCircleMeasure_type :=
  fun ψ r => angularProbability.map (ψ ∘ circleMap 0 r)

/-- Weak-limit characterization and Green's identity for harmonic measure at zero
on an arbitrary bounded simply connected plane domain containing zero. -/
def harmonicMeasureAtZero_type : Prop :=
  ∀ {O : Set ℂ} {ψ φ : ℂ → ℂ},
    IsOpen O → IsSimplyConnected O → Bornology.IsBounded O → (0 : ℂ) ∈ O →
    BiholomorphicPair Base.unitDisk O ψ φ → ψ 0 = 0 →
    ∃ μ : ProbabilityMeasure ℂ,
      Tendsto (riemannCircleMeasure ψ) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 μ) ∧
      (μ : Measure ℂ).support ⊆ frontier O ∧
      (∀ u : ℂ → ℝ, ContinuousOn u (closure O) → HarmonicOn O u →
        (∫ z, u z ∂(μ : Measure ℂ)) = u 0) ∧
      (∀ (V : Set ℂ) (η : ℂ → ℝ), IsOpen V → closure O ⊆ V → ContDiffOn ℝ ∞ η V →
        IntegrableOn (fun z => Green.planeGreen O 0 z * Δ η z) O Base.planeArea ∧
        (∫ z, η z ∂(μ : Measure ℂ)) =
          η 0 + (2 * Real.pi)⁻¹ *
            ∫ z in O, Green.planeGreen O 0 z * Δ η z ∂Base.planeArea)

end Specs.YeChenExp.CHarmonicBoundary
