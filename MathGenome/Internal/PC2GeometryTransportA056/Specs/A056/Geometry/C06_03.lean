import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCauchy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GProjectionValuation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteiner

namespace A056.Geometry.C06_03Spec

def cauchy : Prop := GCauchySpec.cauchy_projection

def kubota : Prop :=
  ∀ {n k : ℕ}, k ≤ n → ∀ (V : G n k) (K : Set (E n)), IsCompact K → Convex ℝ K →
    meanProjectedVolume V K =
      ((κ k).toReal * (κ (n-k)).toReal / ((n.choose k : ℝ) * (κ n).toReal)) *
        intrinsicVolumeSet k K

end A056.Geometry.C06_03Spec
