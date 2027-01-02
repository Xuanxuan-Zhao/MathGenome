import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FlatDirac

noncomputable section
open MeasureTheory UnitAddTorus ExpandedFA.Unbounded
namespace IndexGeometry.AN10.FlatDirac.Specs
open Torus

def regular : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ (S : Type) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Nontrivial S],
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    ∀ (c : Fin d → S →L[ℂ] S), Clifford c →
    ∀ (U : Lp S 2 (haar d) ≃ₗᵢ[ℂ] H d S)
      (M : C(T d,ℂ) →⋆ₐ[ℂ] (H d S →L[ℂ] H d S)),
      (∀ k v, U ((mode k v).toLp 2 (haar d) ℂ) = lp.single 2 k v) →
      (∀ f x, ∀ᵐ t ∂haar d, U.symm (M f (U x)) t = f t • x t) →
    ∀ (D L : Operator ℂ (H d S) (H d S)),
      Acts D (block c) → Acts L (fun k => weight k • (1 : S →L[ℂ] S)) →
    ∀ f : C(T d,ℂ), Torus.Smooth f →
      Triple.Spec.Smooth L (M f) ∧
      ∃ (C : H d S →L[ℂ] H d S) (g : Fin d → C(T d,ℂ)),
        (∀ j x, HasDerivAt (fun t : ℝ => f (x + project (Pi.single j t))) (g j x) 0) ∧
        (∀ x k, C x k = -Complex.I • ∑ j, c j (M (g j) x k)) ∧
        Triple.Spec.BoundedCommutator D (M f) C ∧ Triple.Spec.Smooth L C

end IndexGeometry.AN10.FlatDirac.Specs
