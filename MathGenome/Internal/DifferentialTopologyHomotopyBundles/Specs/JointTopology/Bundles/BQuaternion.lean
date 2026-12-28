import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SpinCover

open scoped Quaternion ContDiff Manifold Matrix
open Specs.GeoEleven.QuaternionMatrices Specs.GeoEleven.QuaternionAction
  Specs.GeoEleven.MatrixModels

namespace JointTopology.Bundles.BQuaternion.Contracts

set_option backward.isDefEq.respectTransparency false in
def quaternionCoverType : Prop :=
  LieGroup (𝓡 3) ∞ UnitQuaternion ∧ SimplyConnectedSpace UnitQuaternion ∧
  ∃ d : ChartedSpace SO3Model SO₃,
    letI := d
    IsManifold 𝓘(ℝ, SO3Model) ∞ SO₃ ∧ LieGroup 𝓘(ℝ, SO3Model) ∞ SO₃ ∧
    ∃ p : UnitQuaternion →* SO₃,
      (∀ q, subgroupMatrixValValue SO₃ (p q) = conjugationMatrix (q : ℍ)) ∧
      (∀ (q : UnitQuaternion) (v : ℍ), v.re = 0 →
        imaginaryQuaternion (subgroupMatrixValValue SO₃ (p q) *ᵥ imaginaryCoordinates v) =
          (q : ℍ) * v * star (q : ℍ)) ∧
      IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, SO3Model) ∞ p ∧
      IsCoveringMap p ∧ Function.Surjective p ∧
      (∀ q, p q = 1 ↔ (q : ℍ) = 1 ∨ (q : ℍ) = -1) ∧
      ∀ g : SO₃, ∃ (q : UnitQuaternion) (v : ℍ) (θ : ℝ),
        p q = g ∧ v.re = 0 ∧ ‖v‖ = 1 ∧
        (q : ℍ) = ↑(Real.cos (θ / 2)) + Real.sin (θ / 2) • v ∧
        (q : ℍ) * v * star (q : ℍ) = v

end JointTopology.Bundles.BQuaternion.Contracts
