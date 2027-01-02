import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PolyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalInterpolation

noncomputable section
namespace Specs.IndexGeometry.TOP08.CubeExtension
open IndexGeometry.TOP08.Refinement IndexGeometry.TOP08.Interpolation
open _root_.IndexGeometry.TOP08.PolyMetric _root_.IndexGeometry.TOP08.Structures

/-- Q can be the middle cube and R the outer cube. The old and new copies
have linear left inverses given by projections in the product realization. -/
def extend : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (A : Set (Patch X F)), ChartFamily A →
  ∀ (K : Mesh E) (f : E → X), Admissible A K f →
  ∀ a ∈ A, ∀ (V : Set F) (i : F → X), IsOpen V → ContinuousOn i V →
    Set.MapsTo a.coord a.dom V → Set.MapsTo i V a.dom → Set.InvOn i a.coord a.dom V →
  ∀ (Q R : Set F), Poly Q → IsCompact R → Q ⊆ interior R → R ⊆ V →
  ∀ D : Set (Set E), Family (space K) D →
  ∀ ε : ℝ, 0 < ε →
  ∃ (L : Mesh E) (h : E → X) (u : E → F) (S : Set E),
    Subdivision K L ∧ IsCompact S ∧ S ⊆ space K ∩ f ⁻¹' a.dom ∧
    SmallChange L u ε ∧ Changed (space K) S a f h u ∧ Admissible A L h ∧
    (∀ x ∈ space K, f x ∉ a.dom → h x = f x) ∧
    ∃ (M : Mesh (E × F × ℝ)) (g : E × F × ℝ → X)
      (j : E → E × F × ℝ) (k : F → E × F × ℝ),
      Piecewise (space K) j ∧ Piecewise Q k ∧
      (∀ x ∈ space K, (j x).1 = x ∧ g (j x) = h x) ∧
      (∀ y ∈ Q, (k y).2.1 = y ∧ g (k y) = i y) ∧
      space M = j '' space K ∪ k '' Q ∧ Full M (j '' space K) ∧ Full M (k '' Q) ∧
      (∀ B ∈ D, Full M (j '' B)) ∧ Admissible A M g
end Specs.IndexGeometry.TOP08.CubeExtension
