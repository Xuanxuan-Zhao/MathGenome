import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedTubeData

noncomputable section
namespace IndexGeometry.TOP08.FramedBinary.Meridian
open FramedSumSpec Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
set_option maxHeartbeats 1500000

open FramedBinarySpec
def existsTubeType : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    (P : Space) (S : FramedSumSpec.Sphere P) (h : P.dim + P.dim = R.M.dim)
    (l r : Sheet S R b h) {ι : Type} [Finite ι] (o : ι → Sheet S R b h),
    let p := family l r o
    (∀ i k j x y z, baseMap (p i).lift x = baseMap (p k).lift y →
      baseMap (p i).lift x = baseMap (p j).lift z →
      (i,x) = (k,y) ∨ (i,x) = (j,z) ∨ (k,y) = (j,z)) →
    (Pairwise fun i k => ∀ x y, baseMap (p i).lift x = baseMap (p k).lift y →
      (IntersectionSpec.block h (derivative (p i).lift x) (derivative (p k).lift y)).det ≠ 0) →
    ∀ c : ℝ, 0 < c → c < 1 →
    Clear l r o c → ∃ ε : ℝ, 0 < ε ∧ Nonempty (Tube l r o ε)

end IndexGeometry.TOP08.FramedBinary.Meridian
