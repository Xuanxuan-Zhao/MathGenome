import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CentralSupport

namespace IndexGeometry.AN10.C06.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.Projections.Spec
universe u

def supportLeast : Prop := Projections.Spec.centralSupportLeast.{u}
def supportCut : Prop := Projections.Spec.centralSupportCut.{u}

def comparison : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∀ p q, isProjection H M p → isProjection H M q →
      ∃ z, isProjection H M z ∧ z ∈ commutant H M ∧
        subequivalent H M (z * p) (z * q) ∧
        subequivalent H M ((1 - z) * q) ((1 - z) * p)

def factorComparison : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isFactor H M →
    ∀ p q, isProjection H M p → isProjection H M q →
      subequivalent H M p q ∨ subequivalent H M q p

end IndexGeometry.AN10.C06.Spec
