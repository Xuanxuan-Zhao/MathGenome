import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WhitneyDisk

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP08 IndexGeometry.TOP08.IntersectionSpec
open IndexGeometry.TOP08.Whitney P202Specs.Topology JointTopology.Homotopy.HCover.Spec Set
open IndexGeometry.TOP08.Geometry
namespace Specs.IndexGeometry.TOP08.MiddleFrames

def opposite : Prop :=
  ∀ (M P : Space) [ConnectedSpace M] [ConnectedSpace P] (b : M)
    (h : P.dim + P.dim = M.dim) (o : _root_.IndexGeometry.GEO12.Orientation M) (u : _root_.IndexGeometry.GEO12.Orientation P),
    3 ≤ P.dim → ClosedSpace P → ∀ (f g : C(P,Total b)),
    range f ⊆ interiorLift b → Immersion P M (baseMap f) →
    range g ⊆ interiorLift b → Immersion P M (baseMap g) →
    ∀ (A B : Sheet M (P.dim - 1)) (φ ψ : Strip (P.dim - 1) → P),
    Patch P φ A.U → Patch P ψ B.U →
    EqOn A.f (baseMap f ∘ φ) A.U → EqOn B.f (baseMap g ∘ ψ) B.U →
    (∀ t ∈ ({-1,1} : Set ℝ), baseMap f (φ (t,0)) = baseMap g (ψ (t,0))) →
    (∀ t ∈ ({-1,1} : Set ℝ),
      (block h (derivative f (φ (t,0))) (derivative g (ψ (t,0)))).det ≠ 0) →
    orientedSign h o u f g (φ (1,0)) (ψ (1,0)) =
      -orientedSign h o u f g (φ (-1,0)) (ψ (-1,0)) → Opposite A B

end Specs.IndexGeometry.TOP08.MiddleFrames
