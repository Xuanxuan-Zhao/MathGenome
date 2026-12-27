import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

namespace JointAnalysis.AN07

/-- The continuous linear tests dominated by the seminorm (AN07-D03-01).
The set itself can be formed before checking continuity of the seminorm. -/
def dualDisk {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : Seminorm 𝕜 E) : Set (E →L[𝕜] 𝕜) :=
  {f | ∀ x : E, ‖f x‖ ≤ p x}

namespace DualDiskSpec

def diskType := ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
  ExpandedFA.P1.LCS 𝕜 E → ∀ p : Seminorm 𝕜 E, Continuous p → Set (E →L[𝕜] 𝕜)

def diskValue : diskType := fun {_ E} _ _ _ _ _ _ _ _ p _ =>
  {f | ∀ x : E, ‖f x‖ ≤ p x}

end DualDiskSpec
end JointAnalysis.AN07
