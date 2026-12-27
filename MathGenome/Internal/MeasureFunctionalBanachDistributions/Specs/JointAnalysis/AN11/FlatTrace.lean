import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LipschitzDomains
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.FlatExactTrace

/-! Flat part of AN11-C05-04. The ambient dimension is m+1.
The boundary carries product Lebesgue measure in the nonvertical
coordinates, including the one-point empty product at m = 0. -/
open Set MeasureTheory P102.U4 P102.Trace
open scoped ENNReal

namespace JointAnalysis.AN11.Expected

def FlatTraceExists : Prop :=
  ∀ (m : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∃ T : HalfSobolev m 𝕜 p →L[𝕜] BoundaryLp m 𝕜 p, IsFlatTrace T

def FlatTraceRestriction : Prop :=
  ∀ (m : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ T : HalfSobolev m 𝕜 p →L[𝕜] BoundaryLp m 𝕜 p, IsFlatTrace T →
    ∀ u f, ContinuousOn f {x : Space (m+1) | 0 ≤ x (Fin.last m)} →
      sobolevUnderlying u =ᵐ[volume.restrict (H m)] f →
      (fun z => T u z) =ᵐ[volume] fun z => f (point m z 0)

def FlatTraceKernel : Prop :=
  ∀ (m : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ T : HalfSobolev m 𝕜 p →L[𝕜] BoundaryLp m 𝕜 p, IsFlatTrace T →
    ∀ u, (T u = 0 ↔ u ∈ sobolevZeroSubmodule 𝕜 (halfSpace m) 1 p) ∧
      (T u = 0 ↔ ∃ w : Sobolev (d := m+1) 𝕜 ⊤ 1 p,
        sobolevUnderlying w = lpZeroExtension (halfSpace m) p (sobolevUnderlying u))

def FlatTraceEndpoint : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (𝕜 : Type) [RCLike 𝕜],
    ∀ T : HalfSobolev m 𝕜 1 →L[𝕜] BoundaryLp m 𝕜 1, IsFlatTrace T →
    ∀ g, ∃ u, T u = g ∧ ‖u‖ ≤ C * ‖g‖

end JointAnalysis.AN11.Expected
