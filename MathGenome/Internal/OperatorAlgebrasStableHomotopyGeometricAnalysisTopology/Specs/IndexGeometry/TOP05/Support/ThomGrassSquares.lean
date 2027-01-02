import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec JointTopology.Bundles
open scoped unitInterval

def grassSquaresSpec : Prop :=
  ∀ (B : BU) (_F : BottSystem B) (m N : ℕ),
    let G := Grass.Plane ℂ m ↑N
    let X := G × G
    ∀ (z1 z0 s : C(X, B.Space)) (d : ContinuousMap.Homotopy z1 z0)
      (h1 : ContinuousMap.Homotopy z1 s) (h0 : ContinuousMap.Homotopy z0 s),
      ∃ q : C(I × X, C(I, B.Space)),
        (∀ t x, q (t,x) 0 = d (t,x)) ∧ (∀ t x, q (t,x) 1 = s x) ∧
        (∀ u x, q (0,x) u = h1 (u,x)) ∧ (∀ u x, q (1,x) u = h0 (u,x))

end IndexGeometry.TOP05.ThomFunctor.Exterior
