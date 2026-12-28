import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces

open D12Complex.Surfaces
universe u

namespace Specs.FourVolumeAnalysis.AN04

def surfaceLog_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {S : RiemannSurface X} {f : X → ℂ}, ScalarHolomorphic S f → (∀ x, f x ≠ 0) →
      ∃ L : X → ℂ, ScalarHolomorphic S L ∧ ∀ x, Complex.exp (L x) = f x

def surfaceSqrt_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {S : RiemannSurface X} {f : X → ℂ}, ScalarHolomorphic S f → (∀ x, f x ≠ 0) →
      ∃ g : X → ℂ, ScalarHolomorphic S g ∧ ∀ x, g x ^ 2 = f x

end Specs.FourVolumeAnalysis.AN04
