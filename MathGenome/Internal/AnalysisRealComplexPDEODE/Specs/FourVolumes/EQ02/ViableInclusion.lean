import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set
namespace FourVolumes.EQ02.Specs

def viableInclusion : Prop :=
  ∀ {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))},
    IsClosed K → CompactValuesOn K F → ConvexValuesOn K F → InclusionUSCOn K F →
    ((∀ z ∈ K, ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = z ∧ InclusionPath K F (Icc 0 T) x) ↔
      ∀ z ∈ K, (F z ∩ nagumoCone K z).Nonempty)

end FourVolumes.EQ02.Specs
