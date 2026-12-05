import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals (Operator Kernel StandardKernel)
noncomputable section

abbrev WeightedComplexLp {d : ℕ} (p : ℝ) (w : Point d → ℝ) :=
  Lp ℂ (ENNReal.ofReal p) (weightMeasureValue w)

abbrev WeightedComplexOperator {d : ℕ} (p : ℝ) (w : Point d → ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :=
  WeightedComplexLp p w →L[ℂ] WeightedComplexLp p w

/-- Agreement with the initial Lebesgue L² action on the full intersection. -/
def WeightedOperatorAgrees {d : ℕ} (T : Operator d) {p : ℝ} {w : Point d → ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (S : WeightedComplexOperator p w) : Prop :=
  ∀ (f : Point d → ℂ) (h₂ : MemLp f 2 volume)
    (hp : MemLp f (ENNReal.ofReal p) (weightMeasureValue w)),
    (S (hp.toLp f) : Point d → ℂ) =ᵐ[volume] (T (h₂.toLp f) : Point d → ℂ)

/-- The weighted norm estimate on smooth compactly supported tests. -/
def SingularOperatorTestBound : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (p : ℝ) (w : Point d → ℝ), 1 < p → isApValue p w →
    ∃ C : ℝ≥0, ∀ (f : Point d → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      let h₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
      weightedLpNormValue p w (T (h₂.toLp f) : Point d → ℂ) ≤
        (C : ℝ≥0∞) * weightedLpNormValue p w f

/-- The unique bounded complex-linear extension to weighted Lᵖ. -/
def SingularOperatorExtension : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (p : ℝ) (w : Point d → ℝ) (hp : 1 < p), isApValue p w →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
    ∃! S : WeightedComplexOperator p w, WeightedOperatorAgrees T S

end

end Specs.AN06.Weighted
