import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.ElementaryMaps

namespace FourVolumeAnalysis.AN04

/-- Normalized univalence on the open unit disk (AN-04, §8.1). -/
def NormalizedUnivalent (f : ℂ → ℂ) : Prop :=
  D12Complex.HolomorphicOn D12Complex.unitDisk f ∧
  Set.InjOn f D12Complex.unitDisk ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- The coefficient of z² at zero for a function holomorphic near zero. -/
noncomputable def secondCoefficient (f : ℂ → ℂ) : ℂ :=
  deriv (deriv f) 0 / 2

end FourVolumeAnalysis.AN04

namespace Specs.FourVolumeAnalysis.AN04.Univalent

def NormalizedUnivalent_type := (ℂ → ℂ) → Prop
def secondCoefficient_type := (ℂ → ℂ) → ℂ

end Specs.FourVolumeAnalysis.AN04.Univalent
