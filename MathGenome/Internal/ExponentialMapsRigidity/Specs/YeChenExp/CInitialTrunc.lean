import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CHarmonicBoundary
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.CInitialTrunc

open CChainDef CTruncDef
open CHarmonicBoundary (riemannCircleMeasure)
open Geometry (normalizedRiemannPair)
open Green (planeGreen)

/-- The initial conformal-radius loss equals the harmonic boundary average.
For small radius ratios both the exterior Green height and the harmonic mass of
the cutting circle have a square-root bound. -/
def chainInitialTruncation_type : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
      IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
      ∀ r : ℝ, 0 < r →
        let O := chainTruncatedComponent U r 0
        let s := chainInitialRadius Ω / r
        ∃ μ : ProbabilityMeasure ℂ,
          Tendsto (riemannCircleMeasure (normalizedRiemannPair O 0).1)
            (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 μ) ∧
          (μ : Measure ℂ).support ⊆ frontier O ∧
          chainTruncationLoss U r 0 = ∫ z, planeGreen (U 0) 0 z ∂(μ : Measure ℂ) ∧
          chainTruncationLoss U r 0 ≤ C * s ∧
          (s ≤ 1 / 16 →
            (∀ z : ℂ, r / 4 ≤ ‖z‖ → planeGreen (U 0) 0 z ≤ C * Real.sqrt s) ∧
            (μ : Measure ℂ).real (Metric.sphere 0 (r / 2)) ≤ C * Real.sqrt s)

end Specs.YeChenExp.CInitialTrunc
