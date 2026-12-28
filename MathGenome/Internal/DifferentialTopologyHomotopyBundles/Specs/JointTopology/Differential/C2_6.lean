import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCount
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

namespace JointTopology.Differential
open SmoothManifolds ModelData TangentData OrientationData BoundaryOrientationData DetData CountData Topology
open scoped SmoothManifolds.BoundaryConeData
universe u

/-- TOP02-2.6. Finiteness, invariance, arbitrarily close representatives,
and unique values on the continuous homotopy class of each smooth map. -/
def countInvarianceType : Prop :=
  ∀ {r n k : ℕ} {a b c : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Manifold r a X) (T : Manifold n b Y) {s : Set Y} (R : Manifold k c s),
    IsClosedManifold A → k + r = n → IsClosed s → IsBoundaryless T → IsBoundaryless R →
    IsSmoothEmbedding R T Subtype.val →
    (∀ f : X → Y, IsSmooth A T f → IsTransverse A T R f → (f ⁻¹' s).Finite) ∧
    (∀ (f g : X → Y) (h : HasFiniteTransversePreimageValue A T R f)
      (l : HasFiniteTransversePreimageValue A T R g) (H : unitInterval × X → Y),
      Continuous H → (∀ x, H (0,x) = f x) → (∀ x, H (1,x) = g x) →
      modTwoCountValue A T R f h = modTwoCountValue A T R g l ∧
      ∀ (o : SmoothOrientation A) (D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val)
        (ν : Coorientation R T Subtype.val D),
        signedCountValue A T R o ν f h = signedCountValue A T R o ν g l) ∧
    ∀ (f : X → Y) (hf : IsSmooth A T f),
      (∀ W ∈ @nhds _ (smoothTopology A T) (show SmoothMaps A T from ⟨f,hf⟩),
        ∃ g : SmoothMaps A T, g ∈ W ∧ HasFiniteTransversePreimageValue A T R g.val ∧
          ∃ H, IsSmoothHomotopy A T f g.val H) ∧
      (∃! z, IsModTwoCountOfClassValue A T R f z) ∧
      ∀ (o : SmoothOrientation A) (D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val)
        (ν : Coorientation R T Subtype.val D), ∃! z, IsSignedCountOfClassValue A T R o ν f z

end JointTopology.Differential
