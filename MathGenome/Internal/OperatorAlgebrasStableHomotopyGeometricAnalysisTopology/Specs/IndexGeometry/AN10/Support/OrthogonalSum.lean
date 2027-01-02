import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Projections

namespace IndexGeometry.AN10.OrthogonalSum.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec
open IndexGeometry.AN10.Projections.Spec Filter
universe u v

def partialIsometrySum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ (ι : Type v) (V : ι → Operator H), (∀ i, V i ∈ M) →
    (∀ i, IsStarProjection (star (V i) * V i)) →
    (∀ i, IsStarProjection (V i * star (V i))) →
    Pairwise (fun i j => (star (V i) * V i) * (star (V j) * V j) = 0) →
    Pairwise (fun i j => (V i * star (V i)) * (V j * star (V j)) = 0) →
    ∃ T ∈ M, Tendsto (fun s : Finset ι => ∑ i ∈ s, V i) atTop (@nhds _ (strongStar H) T) ∧
      let joined := fun (P : ι → Operator H) (Q : Operator H) =>
        isProjection H M Q ∧
        Tendsto (fun s : Finset ι => ∑ i ∈ s, P i) atTop (@nhds _ (sot H) Q) ∧
        (∀ i, subprojection H M (P i) Q) ∧
        ∀ R, isProjection H M R → (∀ i, subprojection H M (P i) R) → subprojection H M Q R
      joined (fun i => star (V i) * V i) (star T * T) ∧
      joined (fun i => V i * star (V i)) (T * star T)

end IndexGeometry.AN10.OrthogonalSum.Spec
