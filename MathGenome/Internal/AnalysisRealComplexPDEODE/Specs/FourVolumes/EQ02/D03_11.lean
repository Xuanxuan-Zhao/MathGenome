import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ConstrainedPaths

open Set FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02.D03_11
universe u

def composition : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (F : E → Set E) (ξ : E) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
    InclusionReachable K F (t+s) (add_nonneg ht hs) ξ =
      ⋃ y ∈ InclusionReachable K F s hs ξ, InclusionReachable K F t ht y

def reachableSets : Prop :=
  composition.{u} ∧ D03_10.wholePaths.{u} ∧
  (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} {c : ℝ}, CompactValuesOn univ F → ConvexValuesOn univ F →
    InclusionUSCOn univ F → 0 ≤ c → (∀ x, ∀ v ∈ F x, ‖v‖ ≤ c * (1 + ‖x‖)) →
    ∀ ξ : E, ∃ x, InclusionPath univ F (Ici 0) x ∧ x 0 = ξ) ∧
  ConstrainedPaths.constrainedPathsType.{u}

end Specs.FourVolumes.EQ02.D03_11
