import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The pointwise Cotlar inequality on test functions in AN-06, Theorem 2.4. -/

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

noncomputable section

/-- The bound uses uncentered cube averages and one finite constant for all
smooth compactly supported inputs and all evaluation points. -/
def cotlarInequalityType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
    StandardKernel T K α A → ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (f : Euclidean d → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) f) (hcf : HasCompactSupport f)
        (x : Euclidean d),
        let hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hcf
        maximalTruncation K f x ≤ (C : ℝ≥0∞) *
          ((Geometry.cubeMaximalValue
            (fun y => ((‖T (hf₂.toLp f) y‖ ^ δ : ℝ) : ℂ)) x) ^ (1 / δ) +
            Geometry.cubeMaximalValue f x)

/-- The maximal term is independent of the representative of the output. -/
def cubeMaximalNormRpowCongrType : Prop :=
  ∀ {d : ℕ} {g h : Euclidean d → ℂ}, g =ᵐ[volume] h → ∀ δ : ℝ,
    Geometry.cubeMaximalValue (fun y => ((‖g y‖ ^ δ : ℝ) : ℂ)) =
      Geometry.cubeMaximalValue (fun y => ((‖h y‖ ^ δ : ℝ) : ℂ))

end

end Specs.AN06.SingularIntegrals
