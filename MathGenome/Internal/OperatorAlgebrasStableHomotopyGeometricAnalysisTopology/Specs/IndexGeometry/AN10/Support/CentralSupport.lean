import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

noncomputable section
namespace IndexGeometry.AN10.Projections.Spec
open IndexGeometry.AN10.Star.Spec
universe u

abbrev SupportType := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], StarSubalgebra ℂ (Operator H) → Operator H → Operator H

def centralSupport : SupportType.{u} := fun H _ _ _ M p =>
  (Submodule.span ℂ {y : H | ∃ a ∈ M, ∃ x : H, a (p x) = y}).topologicalClosure.starProjection

def centralSupportLeast : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∀ p, isProjection H M p →
      subprojection H M p (centralSupport H M p) ∧
      centralSupport H M p ∈ commutant H M ∧
      ∀ e, subprojection H M p e → e ∈ commutant H M →
        subprojection H M (centralSupport H M p) e

def centralSupportCut : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∀ p, isProjection H M p → ∀ e, isProjection H M e → e ∈ commutant H M →
      centralSupport H M (e * p) = e * centralSupport H M p

end IndexGeometry.AN10.Projections.Spec
