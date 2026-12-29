import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ReducedRank
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_IDEAL

open Filter Topology
universe u
namespace FourVolumes.AN05.Expected

/-- Corollary 7.6 in an open ambient domain. Interior is relative to Z. -/
def singularLocus : Prop :=
  ∀ {n : ℕ} {U Z : Set (Cn n)}, IsAnalyticSubset U Z →
    IsAnalyticSubset U {x | x ∈ Z ∧ ¬ ∃ k, ReducedRegularAt Z x k} ∧
    interior {x : Z | ¬ ∃ k, ReducedRegularAt Z x.val k} = ∅

/-- The rank test in coordinates centered at the germ, throughout a
sufficiently small representative, for generators of the full reduced ideal. -/
def singularRank : Prop := reducedRank

/-- Intrinsic formulation and identification in every local model. -/
def spaceSingularLocus : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X), SpaceReduced A →
    SpaceAnalyticSubset A {x | ¬ RegularPoint A x} ∧
    interior {x | ¬ RegularPoint A x} = ∅ ∧
    ∀ {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain),
      RegularPoint A x.val ↔ ∃ k, ReducedRegularAt (Set.range e.coord) (e.coord x) k

end FourVolumes.AN05.Expected
