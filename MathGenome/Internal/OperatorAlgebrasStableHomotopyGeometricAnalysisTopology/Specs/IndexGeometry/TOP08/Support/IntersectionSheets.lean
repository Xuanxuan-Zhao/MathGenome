import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

namespace IndexGeometry.TOP08.IntersectionSheetsSpec
open GEO12 Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec Set

def evaluate : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (p q : ℕ) (h : p+q=M.dim),
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] (f : C(X,Total b)) (g : C(Y,Total b))
    (c : Cn X p) (d : Cn Y q), cycle c → cycle d →
    range f ⊆ interiorLift b → range g ⊆ interiorLift b →
    ∀ (s : Finset (X × Y)) (z : X × Y → ℤ), (∀ i, i ∈ s ↔ f i.1 = g i.2) →
    (∀ i ∈ s, Hit h o f g c d i.1 i.2 (z i)) →
    ∀ φ, Dual o h (imageChain g d) φ → φ (imageChain f c) = ∑ i ∈ s, z i

end IndexGeometry.TOP08.IntersectionSheetsSpec
