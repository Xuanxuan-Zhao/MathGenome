import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands

namespace JointTopology.Bands
open HandleData Cap Classical
universe u

def classifyDiskBandType : Prop :=
  ∀ (W : Body.{u} 2) (a : Wall 1 1 → W.X) (Y : Body.{u} 2),
    Disks W 1 → Attachment W Y a →
    if Untwisted (W := W) a then Annuli Y 1 else Mobius Y

end JointTopology.Bands
