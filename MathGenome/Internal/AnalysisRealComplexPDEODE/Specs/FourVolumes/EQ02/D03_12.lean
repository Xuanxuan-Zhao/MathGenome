import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ViableInclusion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.StrongInclusion

open Set Filter FourVolumes.EQ02
open scoped Topology

namespace Specs.FourVolumes.EQ02.D03_12

def viability : Prop := FourVolumes.EQ02.Specs.viableInclusion

def invariance : Prop := Specs.FourVolumes.EQ02.StrongInclusion.forwardType

/-- Write the cone test on the real line directly in scalar coordinates. -/
def escapeExample : Prop :=
  let F : ℝ → Set ℝ := fun _ => Icc 0 1
  let K : Set ℝ := {0}
  (∀ z ∈ K, ∃ v ∈ F z, liminf (fun h : ℝ =>
    ((Metric.infDist (z + h * v) K / h : ℝ) : EReal)) (𝓝[>] 0) = 0) ∧
  InclusionPath univ F univ (fun _ => 0) ∧
  InclusionPath univ F univ (fun t => t) ∧
  InclusionPath K F univ (fun _ => 0) ∧
  (fun t : ℝ => t) 0 ∈ K ∧
  ∀ t : ℝ, 0 < t → (fun s => s) t ∉ K

end Specs.FourVolumes.EQ02.D03_12
