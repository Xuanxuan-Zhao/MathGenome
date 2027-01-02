import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDiagonal

universe w
namespace IndexGeometry.TOP05.OddCartanBoundSpec
open OddDiagonalSpec

def BoundedType := ∀ {p : ℕ}, Diagonal.{w} p → Prop

def Bounded {p : ℕ} (B : Diagonal.{w} p) : Prop :=
  ∀ r k, ∀ l ∈ (B.D r k).support, l.length = p ∧ ∀ c ∈ l, c.1 ≤ k

def existence : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ B : Diagonal.{w} p, Bounded B

end IndexGeometry.TOP05.OddCartanBoundSpec
