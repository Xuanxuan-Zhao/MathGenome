import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FlagComparison

noncomputable section
open SmoothManifolds.ModelData
namespace IndexGeometry.TOP08.FlagCap
open DualCells LocalSpec Structures FlagComparison
universe v

def statement : Prop :=
  ∀ (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V),
  K.faces.Finite → ∀ h : Triangulation K M, PLTriangulation (patches M.data.atlas) K h →
  ∀ z : ZChain M M.dim, fundamental (bd M) z →
  ∀ w : ZChain M M.dim, oriented h w → relCycle (bd M) w → relZero (bd M) (w-z) →
  ∀ (L : System.{0,v} M) (A B : Set M),
  (A = bd M ∧ B = ∅ ∨ A = ∅ ∧ B = bd M) →
  ∀ p q (e : p+q=M.dim),
    (∀ a : Co L p, flagCocycle h L A a →
      chains h (cap L e a w) ∧ cycle L B (cap L e a w) ∧
      (flagBounds h L B (cap L e a w) ↔ flagExact h L A a)) ∧
    ∀ y : Cn L q, chains h y → cycle L B y →
      ∃ a : Co L p, flagCocycle h L A a ∧ flagBounds h L B (y - cap L e a w)

end IndexGeometry.TOP08.FlagCap
