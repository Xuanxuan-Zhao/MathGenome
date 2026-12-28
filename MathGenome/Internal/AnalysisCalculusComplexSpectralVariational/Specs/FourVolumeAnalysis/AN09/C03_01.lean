import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

namespace Specs.FourVolumeAnalysis.AN09

def continuousNormalCalculus : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (N : H →L[ℂ] H), IsStarNormal N →
    ∃ Φ : C(spectrum ℂ N, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H),
      Isometry Φ ∧
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ N)) = N ∧
      Φ.range = StarAlgebra.elemental ℂ N ∧
      (∀ f : C(spectrum ℂ N, ℂ), spectrum ℂ (Φ f) = Set.range f) ∧
      ∀ Ψ : C(spectrum ℂ N, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H), Isometry Ψ →
        Ψ ((ContinuousMap.id ℂ).restrict (spectrum ℂ N)) = N → Ψ = Φ

end Specs.FourVolumeAnalysis.AN09
