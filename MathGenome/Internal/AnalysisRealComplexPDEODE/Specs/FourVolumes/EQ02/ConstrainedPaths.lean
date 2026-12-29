import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_08
import Mathlib.Topology.MetricSpace.Bounded

open Set FourVolumes.EQ02
noncomputable section
namespace Specs.FourVolumes.EQ02.ConstrainedPaths
universe u

def constrainedPathsType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {G : E → Set E}, K.Nonempty → IsCompact K → Convex ℝ K →
    (∀ x ∈ K, G x ⊆ K ∧ (G x).Nonempty ∧ IsClosed (G x) ∧ Convex ℝ (G x)) →
    InclusionClosedGraphOn K G →
    let F := fun x => (fun g => g - x) '' G x
    CompactValuesOn K F ∧ ConvexValuesOn K F ∧ InclusionUSCOn K F ∧
    (∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ Metric.diam K ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → x + h • v ∈ K) ∧
    (∀ ξ ∈ K, ∃ x, InclusionPath K F (Ici 0) x ∧ x 0 = ξ) ∧
    (∀ I : Set ℝ, 0 ∈ I → I ⊆ Ici 0 → ∀ x, InclusionPath K F I x →
      ∃ y, InclusionPath K F (Ici 0) y ∧ EqOn y x I) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∀ A : Set E, IsCompact A → IsCompact (⋃ ξ ∈ A, InclusionPathsFrom K F T ξ)) ∧
      InclusionPathsUSCOn K F T)

end Specs.FourVolumes.EQ02.ConstrainedPaths
