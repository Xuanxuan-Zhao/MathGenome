import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusCut

noncomputable section
namespace JointTopology.AnnulusSwap
open Cap HandleData GlueData SmoothManifolds ModelData Set
universe u

def recutType : Prop :=
  ∀ (D C : Input.{u} 1) (P : Joined C) (Q : Joined D),
    AnnulusReplacement D C P Q →
    ∀ (W : Set (V 2)) (p : W → P.space.Y) (a : V 2) (r : ℝ),
    IsOpen W → 0 < r → Metric.closedBall a r ⊆ W →
    openProduct (ambient Subtype.val) (charts P.smooth) p →
    range P.space.j ⊆ p '' (Subtype.val ⁻¹' Metric.ball a r) →
    ∃ (E H J : Input.{u} 1) (A : Joined E) (T : Joined H) (R : Joined J)
      (e : A.space.Y → P.space.Y) (f : R.space.Y → Q.space.Y),
      Full E ∧ Disks E.N 1 ∧ Full H ∧ Disks H.N 1 ∧
      Full J ∧ J.M = E.M ∧ J.N = H.M ∧
      IsDiffeomorphism R.smooth Q.smooth f ∧ IsDiffeomorphism A.smooth P.smooth e ∧
      range P.space.j ⊆ interior (range (e ∘ A.space.j)) ∧
      ∃ (K L S : Input.{u} 1) (U : Joined K) (V : Joined L) (Z : Joined S),
        AnnulusReplacement L K U V ∧ Full S ∧ Disks S.M 1 ∧ Disks S.N 1 ∧
        (∃ g, IsDiffeomorphism U.smooth Z.smooth g) ∧
        ∃ g, IsDiffeomorphism V.smooth T.smooth g

end JointTopology.AnnulusSwap
