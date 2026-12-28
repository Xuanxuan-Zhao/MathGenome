import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_04

namespace Specs.FourVolumeAnalysis.AN09

def calculusAgreement : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (N : H →L[ℂ] H), IsStarNormal N →
    ∀ Φ : C(spectrum ℂ N, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H), Isometry Φ →
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ N)) = N →
      (∀ z ∈ resolventSet ℂ N, ∃ k : C(spectrum ℂ N, ℂ),
        (∀ w, k w = (z - w.val)⁻¹) ∧ Φ k = resolvent N z) ∧
      ∀ U : Set ℂ, IsOpen U → ∀ hK : spectrum ℂ N ⊆ U,
        ∀ f : ℂ → ℂ, ∀ hf : DifferentiableOn ℂ f U,
          Φ ⟨fun w => f w.val, (hf.continuousOn.mono hK).domRestrict⟩ = holomorphicValue N U f

end Specs.FourVolumeAnalysis.AN09
