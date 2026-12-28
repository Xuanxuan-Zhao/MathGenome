import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusCylinder

namespace JointTopology.AnnulusSphere
open Cap GlueData SmoothManifolds ModelData AnnulusCylinder
universe u v

def complementType : Prop :=
  ∀ (K S : Input.{u} 1) (U : Joined K) (Z : Joined S),
    Full K → Disks K.N 2 → Full S → Disks S.M 1 → Disks S.N 1 →
    ∀ f, IsDiffeomorphism U.smooth Z.smooth f → Annular K.M

def replacementPresentationType : Prop :=
  ∀ (K L S : Input.{u} 1) (U : Joined K) (V : Joined L) (Z : Joined S),
    AnnulusReplacement L K U V → Full S → Disks S.M 1 → Disks S.N 1 →
    ∀ f, IsDiffeomorphism U.smooth Z.smooth f →
    ∀ {X : Type v} [TopologicalSpace X] {k : ModelKind} (T : Manifold 2 k X)
      (g : V.space.Y → X), IsDiffeomorphism V.smooth T g → Presentation T

end JointTopology.AnnulusSphere
