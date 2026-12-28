import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C05_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.RungeCompact
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.OpenRunge

open D12Complex Set

namespace FourVolumeAnalysis.AN04.C05_01

theorem compactRunge : Specs.FourVolumeAnalysis.AN04.C05_01.compactRunge :=
  RungeCompact.allowedPoles

theorem polynomialRunge : Specs.FourVolumeAnalysis.AN04.C05_01.polynomialRunge :=
  RungeCompact.polynomialApproximation

theorem openRunge : Specs.FourVolumeAnalysis.AN04.C05_01.openRunge := by
  intro Ω A f hΩ hmeet hf
  let S := (sphereFinite '' Ω)ᶜ
  have hm : ∀ p ∈ S, (connectedComponentIn S p ∩ (A ∩ S)).Nonempty := by
    intro p hp
    obtain ⟨q, hq, hA⟩ := hmeet p hp
    exact ⟨q, hq, hA, connectedComponentIn_subset S p hq⟩
  obtain ⟨P, Q, hQ, hpoles, hfin, hhol, hlim⟩ :=
    D12Complex.OpenRunge.open_runge Ω (A ∩ S) f hΩ inter_subset_right hm hf
  exact ⟨P, Q, hQ, hpoles, hfin, hhol,
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mpr
      (fun K hsub hK => hlim K hK hsub)⟩

end FourVolumeAnalysis.AN04.C05_01
