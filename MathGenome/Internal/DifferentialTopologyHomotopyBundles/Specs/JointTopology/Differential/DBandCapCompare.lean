import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands

namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds ModelData Set
universe u

def PartialCap (C : Input.{u} 1) (Z : Space C) {k : ModelKind} (S : Manifold 2 k Z.Y) : Prop :=
  (∃ n, Disks C.N n) ∧ range C.G.map = boundary C.N.smooth ∧
  IsSmoothEmbedding C.M.smooth S Z.i ∧ IsSmoothEmbedding C.N.smooth S Z.j ∧
  openProduct (pair (charts C.A.smooth) (ambient Subtype.val)) (charts S) Z.seam ∧
  boundary S = Z.i '' (boundary C.M.smooth \ range C.F.map)

def compareCapsType : Prop :=
  ∀ (C D : Input.{u} 1) (Z : Space C) (W : Space D) {k l : ModelKind}
    (S : Manifold 2 k Z.Y) (T : Manifold 2 l W.Y),
    PartialCap C Z S → PartialCap D W T →
    ∀ f, IsDiffeomorphism C.M.smooth D.M.smooth f →
      f '' range C.F.map = range D.F.map → Unchanged ⟨Z.Y,k,S⟩ ⟨W.Y,l,T⟩

def compareFullCapsType : Prop :=
  ∀ (C D : Input.{u} 1) (P : Joined C) (Q : Joined D),
    Caps C → Caps D → Unchanged C.M D.M → Unchanged (resultBody P) (resultBody Q)

end JointTopology.Bands
