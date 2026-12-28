import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandSeams
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandTile

namespace JointTopology.Bands.Planar
open HandleData
universe u

def pasteTileType : Prop :=
  ∀ (W Y : Body.{u} 2) (a : Wall 1 1 → W.X) (A : Attachment W Y a)
    (b : Prop) [Decidable b] (ρ : ℝ), 0 < ρ → ρ < min A.rounding.radius (1/100) →
    ∀ (e : ℝ) (φ : RoundCompare.Profile e), 0 < e → e < ρ/100 →
    A.rounding.graph = -φ.f →
    ∀ (i : W.X → Y.X) (j : Handle 1 1 → Y.X), Seams.CoreMaps A i j →
    ∀ (d : Disk 2 ≃ₜ W.X) (k : Handle 1 1 ≃ₜ Handle 1 1),
    Fitting.Fitted A b (ρ/2) d k → Seams.Crossing (W := W) (Y := Y) i j d k b →
    Presentation Y b φ

end JointTopology.Bands.Planar
