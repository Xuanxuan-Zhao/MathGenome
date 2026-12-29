import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Specs.JointExpansions.AN13

def bestApproximationLp : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 < p) (_ : p < ∞),
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    ∀ (V : Submodule 𝕜 (Lp 𝕜 p μ)) [FiniteDimensional 𝕜 V] (f : Lp 𝕜 p μ),
      (∃! v, IsBest f (V : Set _) v) ∧
      ∀ v ∈ V, IsBest f (V : Set _) v ↔
        ∀ w ∈ V, ∫ x, ‖(f - v) x‖ ^ (p.toReal - 2) •
          (conj ((f - v) x) * w x) ∂μ = 0

end Specs.JointExpansions.AN13
