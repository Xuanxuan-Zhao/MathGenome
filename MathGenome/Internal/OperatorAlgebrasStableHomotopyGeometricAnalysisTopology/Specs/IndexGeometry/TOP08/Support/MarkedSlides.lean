import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_A1

noncomputable section
namespace IndexGeometry.TOP08.MarkedSlidesSpec
open Geometry JointTopology JointTopology.Homotopy JointTopology.Surgery.Whitehead
open P202Specs.Topology TwoLevelSpec BandSpec KTheoryFoundations

def add : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim → ∀ (x : B.M)
    (n : ℕ) (A : FiniteGL (RingOf (Pi1 B.M x)) n), exhibits D x ⟨n,A⟩ false →
    ∀ (i j : Fin n) (ne : i ≠ j),
    let U := finiteTransvection i j ne (1 : RingOf (Pi1 B.M x))
    exhibits D x ⟨n,U * A⟩ false ∧ exhibits D x ⟨n,A * U⟩ false

end IndexGeometry.TOP08.MarkedSlidesSpec
