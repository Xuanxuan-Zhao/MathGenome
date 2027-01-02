import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingCollarTransfer

noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology JointTopology.HandleData SmoothManifolds.ModelData
open SmoothManifolds.BoundaryData
open IndexGeometry.TOP08.Geometry IndexGeometry.TOP08.Surgery
namespace IndexGeometry.TOP08.LevelCharts

abbrev Region (r : ℝ) := {u : Plane | |u.1| < r ∧ |u.2| < r ∧ (0 ≤ u.2 ∨ u.1 ≤ 0)}

def CoverType : Prop :=
  ∀ {M : Space} {p q : ℕ} {A : Datum M p q} (G : Germs A),
    (∀ z, 0 < z.2.val → G.radial z ∉ range A.a) →
    (∀ z, G.radial z ∈ M.model.interior M) →
    IsClosedEmbedding (cylinder A) → IsClosedEmbedding (block A) →
    IsClosedEmbedding (outgoingMap A) →
    (∀ x y, cylinder A x = block A y ↔
      ∃ z : Foot p q, x = (A.a z,1) ∧ y = (edge z.1,z.2)) →
    IsClosed (exterior A) → CollarTransfer.CylinderCases G →
    (∀ r : ℝ, 0 < r → r < G.width →
      ∃ j : RingFace p q × Region r → Trace A, IsOpenEmbedding j ∧
        ∀ x, corner A G x.1 x.2.val (j x)) →
    (∀ {z u b c}, corner A G z u b → corner A G z u c → b = c) →
    (∀ z (u : Plane), (u.1 ∈ Ioo (-G.width) G.width ∧ u.2 ∈ Ioo (-G.width) G.width) →
      ∀ b, corner A G z u b → (b ∈ range (outgoingMap A) ↔ u.1-u.2 = |u.1+u.2|)) →
    ∀ x : Outgoing A, ∃ e : ModelChart (p+q+1) .halfSpace (Outgoing A),
      ((∀ b ∈ e.source, (∃ y : G.B, outgoingMap A b = cylinder A (G.side.incl y,1)) ↔
        (e b).val ∈ modelFace (p+q+1) .halfSpace) ∧
      ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → Outgoing A) (t : s), f t ∈ e.source →
        (outgoingPlots A G s f t ↔ ContinuousAt f t ∧
          ambient id s (fun y => (e (f y)).val) t)) ∧ x ∈ e.source

end IndexGeometry.TOP08.LevelCharts
