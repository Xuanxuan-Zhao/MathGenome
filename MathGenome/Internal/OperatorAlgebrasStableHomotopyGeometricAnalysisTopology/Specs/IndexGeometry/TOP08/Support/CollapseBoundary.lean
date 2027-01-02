import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseFiltered

noncomputable section
namespace IndexGeometry.TOP08.CollapseComparison
open TOP05.Couples JointGeometry.Spectra.Specs P202.Cellular ThomFamily
open FibreEvaluationSpec SectionModel CellPages CellPages.SectionIncidence
open CollapseDualitySpec FilteredPairing.Transport FibreCone
open scoped unitInterval Classical
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

structure BoundaryData {X U V : TopCat.{u}} [CWStructure X] (p : C(U,X)) (q : C(V,X))
    (k l n : ℕ) (a : classes (bare p l) (n+k+l)) where
  D : FilteredData p q k l n a
  ε : ℤ → ℤ
  unitSign : ∀ i, ε i = 1 ∨ ε i = -1
  normalized : ε 0 = 1
  M : TOP05.Couples.Comparison D.B.S.C (translate D.B.T.couple n)
  columns : ∀ r i, M.f r i = ε i • D.f r i
  layers : ∀ r i, M.g r i = ε i • D.B.g r i
  square : ∀ r x, D.F (D.s (D.B.S.T.f r 0 x)) =
    D.t (D.B.T.target.f (r-n) (0-n) (M.f r 0 x))
  model : Model p q k l n D.B.O D.B.P D.B.L a D.B.S D.B.T M

def boundaryExistence : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : PDSpec.Absolute X n), PDSpec.finiteComplex.{u,u} X n z →
    ∀ (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ a : classes (bare p l) (n+k+l), Nonempty (BoundaryData p q k l n a)
end IndexGeometry.TOP08.CollapseComparison
