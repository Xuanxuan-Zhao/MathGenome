import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PolygonIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.LeftRegularCalculus
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_04

namespace FourVolumeAnalysis.AN09
open Specs.FourVolumeAnalysis.AN09 (polygonCalculusLaws)

universe u

/-- Holomorphic calculus on every induced polygonal boundary, including
boundaries of disconnected domains and domains with holes. -/
theorem polygonCalculus {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] (T : A) (U : Set ℂ)
    (hU : IsOpen U) (hK : spectrum ℂ T ⊆ U) : polygonCalculusLaws T U := by
  obtain ⟨D, Γ, hΓ, hD, hcl, _⟩ := existsPolygonBoundary (spectrum.isCompact T) hU hK
  obtain ⟨unitLaw, coord, poly, laws⟩ := leftRegularCalculus T U hU hK
  refine ⟨⟨D, Γ, hΓ, hD, hcl⟩, ?_, unitLaw, coord, poly, ?_⟩
  · intro V Δ hΔ hV hVU
    have hadm := polygonBoundaryAdmissible hΔ hV hVU
    exact ⟨fun _ hz => not_not.mp (hadm.1 hz).2, fun f hf => (laws f hf).1 Δ hadm⟩
  · intro f hf
    obtain ⟨_, germs, alg, mapping, _⟩ := laws f hf
    exact ⟨mapping, germs, alg⟩

/-- The bounded operator case on a nonzero complex Banach space. -/
theorem operatorPolygonCalculus {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) (U : Set ℂ)
    (hU : IsOpen U) (hK : spectrum ℂ T ⊆ U) : polygonCalculusLaws T U :=
  polygonCalculus T U hU hK

end FourVolumeAnalysis.AN09
