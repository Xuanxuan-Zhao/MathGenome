import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreCellularPages

open CategoryTheory P202.Cellular
namespace IndexGeometry.TOP08.CellPages.DiskShiftSpec
open ThomFamily FibreEvaluationSpec
universe u

def sectionShift : Prop :=
  ∀ {X Y Z : TopCat.{u}} [CWStructure X] (O : Operations.{u}) (_ : Precomposition O)
    (_ : Cancellation O) (p : C(Y,X)) (q : C(Z,X)), Fibration p → Fibration q →
    ∀ (k l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n),
      Nonempty (diskCo O p q k l b n c ≃+ mapsAt O p q k l b (point n c))

def thomShift : Prop :=
  ∀ {X Y : TopCat.{u}} [CWStructure X] (O : Operations.{u}) (_ : Cancellation O)
    (p : C(Y,X)), Fibration p → ∀ (l : ℕ) (b : ℤ) (n : ℕ) (c : CellAt X n),
      Nonempty (diskCh O p l b n c ≃+ thomAt O p l b (point n c))

end IndexGeometry.TOP08.CellPages.DiskShiftSpec
