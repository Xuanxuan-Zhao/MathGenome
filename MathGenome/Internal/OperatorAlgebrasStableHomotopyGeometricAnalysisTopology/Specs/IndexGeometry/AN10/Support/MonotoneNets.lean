import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.InnerProductSpace.Positive

namespace IndexGeometry.AN10.MonotoneNets.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec Filter
universe u v

def strongSupremum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (A : ι → Operator H), (∀ i, 0 ≤ A i) → Monotone A →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∃ L : Operator H, 0 ≤ L ∧ IsLUB (Set.range A) L ∧
      Tendsto A atTop (@nhds _ (sot H) L)

def vonNeumannSupremum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ (ι : Type v) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (A : ι → Operator H), (∀ i, A i ∈ M) → (∀ i, 0 ≤ A i) → Monotone A →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∃ L : Operator H, L ∈ M ∧ 0 ≤ L ∧ IsLUB (Set.range A) L ∧
      Tendsto A atTop (@nhds _ (sot H) L)

def orthogonalSum : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ (ι : Type v) (P : ι → Operator H), (∀ i, P i ∈ M) →
    (∀ i, IsStarProjection (P i)) → Pairwise (fun i j => P i * P j = 0) →
    ∃ Q : Operator H, Q ∈ M ∧ IsStarProjection Q ∧
      Tendsto (fun s : Finset ι => ∑ i ∈ s, P i) atTop (@nhds _ (sot H) Q)
end IndexGeometry.AN10.MonotoneNets.Spec
