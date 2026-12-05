import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

def CubeMaximalBoundType := ∀ {d : ℕ}, ℝ → (Point d → ℝ) → Prop

noncomputable def weakCubeMaximalBoundValue : CubeMaximalBoundType :=
  fun {d} p w =>
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : Point d → ℂ,
      MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
      weightedWeakLpNormValue p w (cubeMaximalValue f) ≤
        C * weightedLpNormValue p w f

noncomputable def strongCubeMaximalBoundValue : CubeMaximalBoundType :=
  fun {d} p w =>
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : Point d → ℂ,
      MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
      weightedLpNormValue p w (cubeMaximalValue f) ≤
        C * weightedLpNormValue p w f

def WeakCubeMaximalBoundIsAp : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 ≤ p → isWeightValue w →
    weakCubeMaximalBoundValue p w → isApValue p w

def StrongCubeMaximalBoundWeak : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 ≤ p →
    strongCubeMaximalBoundValue p w → weakCubeMaximalBoundValue p w

def StrongCubeMaximalBoundIsAp : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 ≤ p → isWeightValue w →
    strongCubeMaximalBoundValue p w → isApValue p w

end Specs.AN06.Weighted
