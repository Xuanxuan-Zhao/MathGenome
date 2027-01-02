import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftCW
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRealization

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec P202.Cellular JointTopology.Homotopy
open scoped unitInterval

private theorem connectedSource {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hf : HPi.Spec.weakEquivalence f) (h : PathConnectedSpace Y) :
    PathConnectedSpace X := by
  obtain ⟨⟨y⟩, hy⟩ := pathConnectedSpace_iff_zerothHomotopy.mp h
  obtain ⟨x, _⟩ := hf.1.2 y
  exact pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨x⟩, ⟨fun a b => hf.1.1 (hy.elim _ _)⟩⟩

/-- Both endpoint inclusions are strict over BU when the cylinder is
classified by the cellular approximation homotopy. -/
theorem leftCWReplacement : leftCWReplacementSpec := by
  intro B P hP
  let X := TopCat.of P.X
  let W := SSet.toTop.obj (TopCat.toSSet.obj X)
  let e : C(W,P.X) := (sSetTopAdj.counit.app X).hom
  obtain ⟨⟨cw⟩, he⟩ := Cellular.singularCounit.1 X
  let : CWStructure W := cw
  let := B.tower.cw
  let D : Base B := ⟨W, P.f.comp e⟩
  obtain ⟨g, hg, ⟨H⟩⟩ := Cellular.relativeCellular
    (P202.Topology.emptySubcomplex W) (P.f.comp e) (by simp [Set.MapsTo])
  let Q : Base B := ⟨W, g⟩
  let R : Base B := ⟨I × W, H.toHomotopy.toContinuousMap⟩
  let a : Over Q R := ⟨sectionAt W 1, H.toHomotopy.map_one_left⟩
  let b : Over D R := ⟨sectionAt W 0, H.toHomotopy.map_zero_left⟩
  let c : Over D P := ⟨e, fun _ => rfl⟩
  exact ⟨Q, R, D, connectedSource e he hP, ⟨cw, hg⟩, a, b, c,
    sectionWeak W 1, sectionWeak W 0, he⟩

end IndexGeometry.TOP05.ThomFunctor.Exterior
