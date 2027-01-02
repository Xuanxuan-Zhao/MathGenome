import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CentralSupport

namespace IndexGeometry.AN10.CentralTypes.Spec
open Star.Spec Projections.Spec
universe u

/-- The join in the projection order is central and is the greatest central
projection under which every nonzero projection contains a nonzero P-piece. -/
def region (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (P : Operator H → Prop) : Prop :=
  ∃ z, isProjection H M z ∧ z ∈ commutant H M ∧
    (∀ q, P q → subprojection H M (centralSupport H M q) z) ∧
    (∀ e, isProjection H M e →
      (∀ q, P q → subprojection H M (centralSupport H M q) e) → subprojection H M z e) ∧
    (∀ p, subprojection H M p z → p ≠ 0 →
      ∃ r, subprojection H M r p ∧ r ≠ 0 ∧ P r) ∧
    ∀ e, isProjection H M e → e ∈ commutant H M →
      (∀ p, subprojection H M p e → p ≠ 0 →
        ∃ r, subprojection H M r p ∧ r ≠ 0 ∧ P r) → subprojection H M e z

def centralRegions : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    region H M (isAbelian H M) ∧ region H M (isFinite H M)

end IndexGeometry.AN10.CentralTypes.Spec
