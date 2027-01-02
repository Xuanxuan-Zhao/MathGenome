import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FlagComparison

namespace IndexGeometry.TOP08.StarPush

def statement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {V : Type}
    {K : Structures.Complex V} (h : Structures.Triangulation K X)
    (F : Finset V), F.Nonempty → F ∈ K.faces →
    ∀ x : X, (h.symm x).val = FlagComparison.bary F →
    ∀ N : Set X, IsOpen N → x ∈ N →
    ∃ H : C(unitInterval × X, X), (∀ y, H (0,y) = y) ∧
      (∀ t y v, (h.symm y).val v = 0 → (h.symm (H (t,y))).val v = 0) ∧
      ∀ y ∉ N, ∃ v ∈ F, (h.symm (H (1,y))).val v = 0

end IndexGeometry.TOP08.StarPush
