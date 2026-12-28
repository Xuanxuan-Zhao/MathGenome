import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTraceJoin

namespace JointTopology.TraceMorse.FitContracts
open SmoothManifolds HandleData SurgeryData Set
universe u

def fitType : Prop :=
  ∀ {d k q : ℕ} {W : Body.{u} (d+1)} {L : Closed.{u} d},
    CompactSpace W.X → ∀ (F : Face W L) (A : Framing L k q),
    let B := boundary W.smooth \ range F.map
    ∃ (Y : Body.{u} (d+1)) (T : Attachment W Y (F.map ∘ A.a))
      (M : Closed.{u} d) (C : Cobordism L M) (D : Collared C)
      (h : C.W.X → ℝ) (i : W.X → Y.X) (j : C.W.X → Y.X),
      Disjoint (T.old '' B) T.rounding.zone ∧ Height D [k] h ∧
      Joined (Y := Y) F D i j ∧ i '' B = T.old '' B

end JointTopology.TraceMorse.FitContracts
