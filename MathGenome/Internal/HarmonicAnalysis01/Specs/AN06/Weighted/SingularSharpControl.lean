import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.DyadicSharpMaximal
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry
open Specs.AN06.SingularIntegrals (Operator Kernel StandardKernel)

/-- Sharp control of the fractional modulus of the initial L² action on smooth,
compactly supported inputs, valid for every representative of that action. -/
def singularSharpControlType : Prop :=
  ∃ C : ℕ → ℝ → ℝ≥0 → ℝ≥0 → ℝ → ℝ≥0,
    ∀ (d : ℕ), 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (G : DyadicGridData d), IsDyadicGridValue G →
    ∀ (f : Point d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      let h₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
      ∀ v : Point d → ℂ, v =ᵐ[volume] (T (h₂.toLp f) : Point d → ℂ) →
        ∀ x : Point d, dyadicSharpMaximalValue G (fun y => ‖v y‖ ^ δ) x ≤
          (C d α A ‖T‖₊ δ : ℝ≥0∞) * cubeMaximalValue f x ^ δ

end Specs.AN06.Weighted
