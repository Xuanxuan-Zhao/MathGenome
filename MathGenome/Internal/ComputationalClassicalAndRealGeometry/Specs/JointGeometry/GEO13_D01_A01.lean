import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Nash

namespace Specs.GEO13_D01_A01

open JointGeometry.Nash

/-- An affine Nash manifold admits a positive Nash function that is proper
for the subspace topology on the manifold. -/
def PositiveProperNash : Prop :=
  ∀ {n : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifold M →
    ∃ h : M → ℝ, IsNashFunction h ∧ (∀ x, 0 < h x) ∧ HasCompactPreimages h

end Specs.GEO13_D01_A01
