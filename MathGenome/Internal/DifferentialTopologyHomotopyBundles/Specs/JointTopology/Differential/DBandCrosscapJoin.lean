import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands

namespace JointTopology.Bands
open HandleData GlueData Cap SmoothManifolds Set
universe u

def crosscapJoinType : Prop :=
  ∀ (X Y : Body.{u} 2) (s : Set X.X)
    (C I : Input.{u} 1) (P : Joined C) (N : Joined I),
    Full C → Full I → Disks C.N 1 → Disks I.N 1 →
    ∀ e : X.X ≃ₜ P.space.Y, IsDiffeomorphism X.smooth P.smooth e →
    e '' s = range P.space.j → RP (resultBody N) →
    ∀ (J : Input.{u} 1) (M : Joined J), Full J → J.M = C.M → J.N = I.M →
    Unchanged Y (resultBody M) → AddCrosscap X Y s

end JointTopology.Bands
