import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerEvaluation

open P202Specs.RelativeSingularChains (Pair)
universe w
namespace IndexGeometry.TOP05.OddBoundarySpec
open OddPowerSpec OddDiagonalSpec OddEvaluationSpec ProductSpec
set_option backward.isDefEq.respectTransparency false

def normalization : Prop := ∀ p : ℕ, Nat.Prime p → Odd p →
  ∀ (D : Diagonal.{w} p) (P : Powers.{w} p), Realizes D P →
    ∀ X n x, regrade (by simp [deg]) (P X 0 n x) = (x : Coh p X n)

def preservation : Prop := ∀ p : ℕ, Nat.Prime p → Odd p →
  ∀ (D : Diagonal.{w} p) (P : Powers.{w} p), Realizes D P →
    ∀ (X : Pair.{w}) i n (x : Coh p (absPair X.sub) n) y, Boundary X x y →
      Boundary X (P _ i n x) (regrade (by unfold deg; omega) (P X i (n+1) y))

end IndexGeometry.TOP05.OddBoundarySpec
