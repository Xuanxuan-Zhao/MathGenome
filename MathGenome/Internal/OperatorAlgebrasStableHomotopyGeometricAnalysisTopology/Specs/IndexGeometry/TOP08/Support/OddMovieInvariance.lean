import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

noncomputable section
namespace IndexGeometry.TOP08.OddMovieInvarianceSpec
open Geometry Quadratic FramedSumSpec P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddCoreUniquenessSpec

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k →
    ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
      (R : NormalMapSpec.Representative (2*k) A) [ConnectedSpace R.M] (b : R.M)
      {P P' : Space}, P.dim = k → P'.dim = k →
    ∀ {S : Sphere P} {S' : Sphere P'}
      {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
      (a : Sheet S R b h) (a' : Sheet S' R b h'), SameCore a a' →
    ∀ d e : Lambda (Pi1 R.M b), DoubleCount a d → DoubleCount a' e →
      project k d = project k e

end IndexGeometry.TOP08.OddMovieInvarianceSpec
