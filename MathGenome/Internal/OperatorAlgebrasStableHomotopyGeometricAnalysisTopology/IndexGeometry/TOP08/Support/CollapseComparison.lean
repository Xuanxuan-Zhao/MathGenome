import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseBoundary

namespace IndexGeometry.TOP08.CollapseComparison

universe u

/-- The comparison for an arbitrary collapse class. The boundary construction
adjusts both maps by a common sign in each total degree, fixing degree zero.
Its model and target square therefore refer to the same comparison. -/
theorem geometric : existence.{u} := by
  intro X U V cw conn n z hz p q k l hp hq op oq a
  obtain ⟨B⟩ := boundaryComparison n z hz p q k l hp hq op oq a
  exact ⟨{
    O := B.D.B.O
    P := B.D.B.P
    L := B.D.B.L
    S := B.D.B.S
    T := B.D.B.T
    M := B.M
    s := B.D.s
    t := B.D.t
    F := B.D.F
    evaluates := B.D.evaluates
    square := B.square
    model := B.model
  }⟩

end IndexGeometry.TOP08.CollapseComparison
