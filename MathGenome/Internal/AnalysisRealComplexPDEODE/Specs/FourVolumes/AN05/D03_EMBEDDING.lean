import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_PROPER
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.MinimalEmbedding

open Topology
namespace FourVolumes.AN05

def EmbeddingDimensionLE {X : TopCat.{0}} (A : ComplexSpace X) (e : ℕ) : Prop :=
  ∀ x : X, ∃ d ≤ e, Minimal.Dimension A x d

/-- A proper closed topological embedding by global sections whose germs
are ambient coordinates in quotient charts of the given structure sheaf. -/
def HasSteinEmbedding {X : TopCat.{0}} (A : ComplexSpace X) (m : ℕ) : Prop :=
  ∃ F : Fin m → GlobalHolomorphic A,
    IsProperMap (tupleValue A F) ∧ IsClosedEmbedding (tupleValue A F) ∧
    ∀ x : X, ∃ C : AnalyticChart A.toLocalComplexSheaf m, ∃ h : x ∈ C.domain,
      Minimal.coords A x C h = (fun i => globalGerm A (F i) x) ∧
      C.coord ⟨x,h⟩ = tupleValue A F x

namespace Expected

def steinEmbedding : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n e : ℕ}, IsStein A → 1 ≤ n →
    DimensionLE A n → EmbeddingDimensionLE A e → HasSteinEmbedding A (n+1+max (n+1) e)

def steinManifoldEmbedding : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {n : ℕ}, IsStein A →
    (∀ x : X, RegularOfDimension A x n) → HasSteinEmbedding A (2*n+2)

def zeroSteinEmbedding : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X) {e : ℕ}, IsStein A →
    DimensionLE A 0 → EmbeddingDimensionLE A e → HasSteinEmbedding A (max 1 e)

end Expected
end FourVolumes.AN05
