import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CauchyKernel
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beurling

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Specs.YeChenExp.CauchyWeak

/-- For compactly essentially supported square-integrable data the area potential
is defined by an absolutely convergent integral almost everywhere. Its weak
Wirtinger derivatives are the Beurling transform of the data and the data itself. -/
def cauchyPotential_weak_type : Prop :=
  ∀ (u : ℂ → ℂ) (K : Set ℂ) (h₂ : MemLp u 2 Base.planeArea),
    IsCompact K →
    (∀ᵐ z ∂Base.planeArea, z ∉ K → u z = 0) →
    (∀ᵐ z ∂Base.planeArea,
      Integrable (fun w => u w * CauchyKernel.cauchyKernel (z - w)) Base.planeArea) ∧
    WeakData.SobolevOn univ (CauchyKernel.cauchyPotential u) ∧
    WeakData.HasWeakDzOn univ (CauchyKernel.cauchyPotential u) (Beurling.S (h₂.toLp u)) ∧
    WeakData.HasWeakDbarOn univ (CauchyKernel.cauchyPotential u) u

end Specs.YeChenExp.CauchyWeak
