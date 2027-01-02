import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PolyMetric

open Classical Topology
namespace Specs.IndexGeometry.TOP08.Admissibility
open _root_.IndexGeometry.TOP08.Structures _root_.IndexGeometry.TOP08.Geometry

/-- The embedding is the given homeomorphism. SmoothTriangulation records the
closed-face extensions and tangential injectivity. The local metric clause
uses the standard linear realization in the coordinates of any finite set
containing all vertices. This formulation includes the empty target. -/
def smooth_admissible : Prop :=
  ∀ (V : Type) (K : Complex V), K.faces.Finite →
  ∀ (M : Space), CompactSpace M → ∀ h : Triangulation K M,
    SmoothTriangulation (patches M.presentation.smoothStructure.val) K h →
    (∀ s ∈ K.faces, s.Nonempty → (∀ t ∈ K.faces, s ⊆ t → t = s) →
      s.card = M.dim + 1) ∧
    (∀ S : Finset V, (∀ s ∈ K.faces, s ⊆ S) →
      let r := fun x : ↥(realization K) => fun i : ↥S => x.val i.val
      ∀ a ∈ patches M.presentation.smoothStructure.val,
      ∀ x : ↥(realization K), h x ∈ a.dom →
        ∃ U ∈ 𝓝 x, ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
          ∀ y ∈ U, ∀ z ∈ U,
            c * dist (r y) (r z) ≤ dist (a.coord (h y)) (a.coord (h z)) ∧
            dist (a.coord (h y)) (a.coord (h z)) ≤ B * dist (r y) (r z)) ∧
    (∃ L : Complex V, L.faces ⊆ K.faces ∧
      ∀ x : ↥(realization K), x.val ∈ realization L ↔ h x ∈ M.model.boundary M)

end Specs.IndexGeometry.TOP08.Admissibility
