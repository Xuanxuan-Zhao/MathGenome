import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulus

noncomputable section
namespace JointTopology.AnnulusCut
open Cap HandleData GlueData SmoothManifolds ModelData Set
universe u

def cutRoundType : Prop :=
  ∀ (C : Input.{u} 1) (P : Joined C) (W : Set (V 2)) (p : W → P.space.Y)
    (a : V 2) (r : ℝ), IsOpen W → 0 < r → Metric.closedBall a r ⊆ W →
    openProduct (ambient Subtype.val) (charts P.smooth) p →
    let B := p '' (Subtype.val ⁻¹' Metric.ball a r)
    let K := p '' (Subtype.val ⁻¹' Metric.closedBall a r)
    ∃ (E : Input.{u} 1) (A : Joined E) (e : A.space.Y → P.space.Y),
      Full E ∧ Disks E.N 1 ∧ IsDiffeomorphism A.smooth P.smooth e ∧
      range (e ∘ A.space.j) = K ∧ interior K = B ∧ range (e ∘ A.space.i) = Bᶜ

end JointTopology.AnnulusCut
