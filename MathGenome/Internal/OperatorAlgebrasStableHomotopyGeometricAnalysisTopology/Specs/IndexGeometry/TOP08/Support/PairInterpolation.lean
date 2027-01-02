import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalInterpolation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Admissible

noncomputable section
open Classical Set
namespace IndexGeometry.TOP08.Comparison
open Refinement PolyMetric Structures
variable {E G F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]

/-- With zero height this describes an ordinary chart disjoint from the boundary.
The polyhedron Q can be any compact polyhedral window in the chart image. -/
structure Window (a : Patch X F) (B : Set X) (l : F →L[ℝ] ℝ) (V Q : Set F) : Prop where
  opened : IsOpen V
  image : a.coord '' a.dom = V ∩ {y | 0 ≤ l y}
  edge : ∀ x ∈ a.dom, x ∈ B ↔ l ≠ 0 ∧ l (a.coord x) = 0
  poly : Poly Q
  inside : Q ⊆ a.coord '' a.dom

def region (a : Patch X F) (Q : Set F) := a.dom ∩ a.coord ⁻¹' Q

def tiles (K : Mesh E) (f : E → X) (a : Patch X F) (Q : Set F) :=
  space K ∩ f ⁻¹' region a Q

def Joined (P : Set E) (R : Set G) (f : E → X) (g : G → X) (j : E → G) : Prop :=
  Piecewise P j ∧ BijOn j P R ∧ EqOn f (g ∘ j) P

structure Step (A : Set (Patch X F)) (a : Patch X F) (B : Set X) (Q : Set F)
    (K L : Mesh E) (f : E → X) (H : ℝ → E → X) (ε : ℝ) : Prop where
  sub : Subdivision K L
  start : EqOn (H 0) f (space K)
  cont : ContinuousOn (fun z : ℝ × E => H z.1 z.2) (Icc 0 1 ×ˢ space K)
  slices : ∀ t ∈ Icc (0 : ℝ) 1, Admissible A L (H t) ∧ SurjOn (H t) (space K) univ ∧
    (∀ x ∈ space K, H t x ∈ B ↔ f x ∈ B)
  small : ∃ D : Set E, IsCompact D ∧ D ⊆ space K ∩ f ⁻¹' a.dom ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ u, SmallChange L u ε ∧ Changed (space K) D a f (H t) u
  boundary : Full L (space K ∩ f ⁻¹' B)
  affine : Piecewise (tiles K (H 1) a Q) (a.coord ∘ H 1)
  onto : BijOn (a.coord ∘ H 1) (tiles K (H 1) a Q) Q

end IndexGeometry.TOP08.Comparison

namespace Specs.IndexGeometry.TOP08.PairInterpolation
open _root_.IndexGeometry.TOP08.Refinement _root_.IndexGeometry.TOP08.PolyMetric
open _root_.IndexGeometry.TOP08.Structures _root_.IndexGeometry.TOP08.Comparison

def pairInterpolation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (X : Type) [TopologicalSpace X] [T2Space X],
  ∀ A : Set (Patch X F), ChartFamily A → ∀ a ∈ A, ∀ B l V Q, Window a B l V Q →
  ∀ (K : Mesh E) (J : Mesh G) (f : E → X) (g : G → X),
    Admissible A K f → Admissible A J g →
    SurjOn f (space K) univ → SurjOn g (space J) univ →
    Poly (space K ∩ f ⁻¹' B) → Poly (space J ∩ g ⁻¹' B) →
  ∀ P R j, P ⊆ space K → R ⊆ space J → Joined P R f g j →
  ∀ ε : ℝ, 0 < ε →
    ∃ L N H I k, Step A a B Q K L f H ε ∧ Step A a B Q J N g I ε ∧
      (∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) (I t ∘ j) P) ∧ EqOn k j P ∧
      let P' := P ∪ tiles K (H 1) a Q
      let R' := R ∪ tiles J (I 1) a Q
      Joined P' R' (H 1) (I 1) k ∧ Full L P' ∧ Full N R' ∧ Matched L N P' R' k
end Specs.IndexGeometry.TOP08.PairInterpolation
