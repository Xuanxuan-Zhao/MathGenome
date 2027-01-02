import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.HilbertTensor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.HilbertSchmidt

noncomputable section
namespace IndexGeometry.AN10.SchmidtModel
open HilbertTensor ExpandedFA.TraceIdeals HilbertSchmidtDefinitions HilbertSchmidtBasis TraceClassDefinitions
open scoped Classical InnerProductSpace
universe u v

/-- Columns indexed by the input basis. Matrix coordinates are indexed (column,row). -/
abbrev HS (I : Type u) (K : Type v) [NormedAddCommGroup K] := SumSpace I K

variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (b : HilbertBasis I ℂ K)

abbrev op : HS I K →ₗ[ℂ] (K →L[ℂ] K) := columnSynthesis b

def Spec.model : Prop := ∀ (I : Type u) (K : Type v) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [Countable I]
    (b : HilbertBasis I ℂ K),
  Function.Injective (op b) ∧
  (∀ A, (∃ X, op b X = A) ↔ IsHilbertSchmidt A) ∧
  (∀ X Y, IsTraceClass ((op b X).adjoint.comp (op b Y)) ∧
    ⟪X,Y⟫_ℂ = trace ((op b X).adjoint.comp (op b Y))) ∧
  (∃ M : HS I K ≃ₗᵢ[ℂ] Scalar (I × I),
    ∀ X i j, M X (j,i) = ⟪b i, op b X (b j)⟫_ℂ) ∧
  (∃ C : K ≃ₗᵢ⋆[ℂ] Scalar I, ∃ U : HS I K ≃ₗᵢ[ℂ] Tensor K (Scalar I),
    ∀ x j, U (lp.single 2 j x) = simple x (C (b j))) ∧
  ∃ L : (K →L[ℂ] K) → (HS I K →L[ℂ] HS I K), ∃ J : HS I K ≃ₗᵢ⋆[ℂ] HS I K,
    (∀ A X, op b (L A X) = A.comp (op b X)) ∧
    (∀ X, op b (J X) = (op b X).adjoint) ∧ Function.Involutive J ∧
    ∀ T, T ∈ Star.Spec.commutant (HS I K) (Set.range L) ↔
      ∃ A, ∀ X, T X = J (L A (J X))

end IndexGeometry.AN10.SchmidtModel
