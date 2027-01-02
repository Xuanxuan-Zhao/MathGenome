import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerEvaluation
noncomputable section
open CategoryTheory HomologicalComplex JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains (Pair inclusion projection)
open Top03.Products.Expected (productSubspaces)
universe w
namespace IndexGeometry.TOP05.OddCartanSpec
open ProductSpec OrdinarySpec BocksteinSpec SmashSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open OddPowerSpec OddEvaluationSpec OddDiagonalSpec

def cartan : Prop := ∀ p : ℕ, Nat.Prime p → Odd p →
  ∀ (D : Diagonal.{w} p) (P : Powers.{w} p), Realizes D P →
  (∀ (X : Pair.{w}) (c : Cups p X), IsCup c →
    ∀ i m n x y, P X i (m+n) (c m n x y) =
      ∑ j ∈ Finset.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P X j.2 n y)) else 0)) ∧
  ∀ X Y : Pair.{w}, IsOpen X.subspace → IsOpen Y.subspace →
    ∀ c : ∀ m n, CrossOp X Y (ZMod p) (ZMod p) (ZMod p) m n,
    (∀ m n, RepresentsCross X Y (LinearMap.mul ℤ (ZMod p)) m n (c m n)) →
    ∀ i m n x y, P (productSubspaces X Y).unionPair i (m+n) (c m n x y) =
      ∑ j ∈ Finset.antidiagonal i, (if h : j.1+j.2=i then
        regrade (by unfold deg; rw [← h]; ring) (c _ _ (P X j.1 m x) (P Y j.2 n y)) else 0)

end IndexGeometry.TOP05.OddCartanSpec
