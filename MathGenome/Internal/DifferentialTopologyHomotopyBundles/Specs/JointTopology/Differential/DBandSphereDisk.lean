import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands

namespace JointTopology.Bands
open GlueData Cap
universe u

def sphereComplementType : Prop :=
  ∀ (I : Input.{u} 1) (N : Joined I), Full I → Disks I.N 1 →
    RoundSphere (resultBody N) → Disks I.M 1

end JointTopology.Bands
