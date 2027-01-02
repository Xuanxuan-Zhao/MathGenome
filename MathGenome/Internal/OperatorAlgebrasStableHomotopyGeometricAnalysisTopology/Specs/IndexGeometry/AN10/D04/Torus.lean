import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiracRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DiracSummability

open MeasureTheory UnitAddTorus FourVolumeAnalysis.AN09 ExpandedFA.Unbounded
open ExpandedFA.SpectralMeasure
namespace IndexGeometry.AN10.FlatDirac.Specs
open Torus

/-- AN-10, 10.6. U gives the normalized Fourier coordinates in which the
polynomial graph, its closure and the multiplication representation are stated. -/
def torus : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Nontrivial S],
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    ∀ (c : Fin d → S →L[ℂ] S), Clifford c →
    ∃ (A : StarSubalgebra ℂ C(T d,ℂ))
      (U : Lp S 2 (haar d) ≃ₗᵢ[ℂ] H d S)
      (M : C(T d,ℂ) →⋆ₐ[ℂ] (H d S →L[ℂ] H d S))
      (D : Operator ℂ (H d S) (H d S))
      (E : ProjectionValuedMeasure ℝ (H d S)),
      (∀ f, f ∈ A ↔ Torus.Smooth f) ∧
      (∀ f k, U f k = mFourierCoeff f k) ∧
      (∀ k v, U ((mode k v).toLp 2 (haar d) ℂ) = lp.single 2 k v) ∧
      (∀ f x, ∀ᵐ t ∂haar d, U.symm (M f (U x)) t = f t • x t) ∧
      closure (PolyGraph c) = (D.graph : Set _) ∧
      Acts D (block c) ∧
      (∀ x : H d S, x ∈ D.domain ↔ Summable (fun k => lengthK k ^ 2 * ‖x k‖ ^ 2)) ∧
      PVMSpec.pvmIntegralValue E Complex.ofReal = D ∧
      Triple.Spec.Regular (A := ↥A) (M.comp A.subtype) D ∧
      (∀ p : ℝ, d < p → Triple.Spec.PSummable (A := ↥A) (M.comp A.subtype) D p) ∧
      LogIdeal.Spec.MemLogIdeal (DiracSummability.power E d)

end IndexGeometry.AN10.FlatDirac.Specs
