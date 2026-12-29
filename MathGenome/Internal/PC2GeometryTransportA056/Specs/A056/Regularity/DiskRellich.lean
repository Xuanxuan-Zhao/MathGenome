import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import MathGenome.Internal.FourierSobolev.Specs.P102.Fractional.Extension
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SobolevSpace

open P102.U4 TopologicalSpace
namespace A056.DiskRellichSpec

def isBoundedLipschitzOpen : Prop :=
  ∀ {n : ℕ} (D : Disk (n+1)), P102.Fractional.IsBoundedLipschitzOpen D.domain

def rellich : Prop :=
  ∀ {n : ℕ} (D : Disk (n+1)),
    let Ω : Opens (Space (n+1)) := ⟨D.domain, Metric.isOpen_ball⟩
    ∀ A : Set (Sobolev ℝ Ω 1 2), Bornology.IsBounded A →
      IsCompact (closure (sobolevUnderlying '' A))

end A056.DiskRellichSpec
