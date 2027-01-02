import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDiagonal

universe w
namespace IndexGeometry.TOP05.OddFaceSpec
open OddDiagonalSpec ProductSpec

def existence : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → ∃ B : Diagonal.{w} p,
    (∀ n r, n * (p - 1) < r → B.D r n = 0) ∧
    ∃ c : ℕ → ZMod p, c 0 = 1 ∧
      ∀ n {X : TopCat.{w}} (a : Co X n (ZMod p)),
        (evaluate a).comp (realize (B.D (n * (p - 1))) X n) = c n • a

end IndexGeometry.TOP05.OddFaceSpec
