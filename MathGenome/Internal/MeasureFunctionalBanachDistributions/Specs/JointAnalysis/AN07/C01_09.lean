import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace JointAnalysis.AN07.C01_09.Spec

universe u v

def RieszLemma : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E), M ≠ ⊤ → IsClosed (M : Set E) →
    ∀ a : ℝ, 0 < a → a < 1 → ∃ x : E, ‖x‖ = 1 ∧ a < Metric.infDist x (M : Set E)

def CompactUnitBall : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    IsCompact (Metric.closedBall (0 : E) 1) ↔ FiniteDimensional 𝕜 E

end JointAnalysis.AN07.C01_09.Spec
