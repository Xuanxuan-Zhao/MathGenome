import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCroftonValuation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_02
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices

namespace A056.Geometry.C06_04Spec

def crofton : Prop :=
  ∀ {n k j : ℕ}, j ≤ k → k ≤ n → ∀ (V : G n k) (K : ConvexBody (E n)),
    affineIntegral V (fun F => intrinsicVolumeSet j ((K : Set (E n)) ∩ F)) =
      ((k.choose j : ℝ) * (κ k).toReal * (κ (n-k+j)).toReal /
        ((n.choose (k-j) : ℝ) * (κ n).toReal * (κ j).toReal)) *
      intrinsicVolume (n-k+j) K

end A056.Geometry.C06_04Spec
