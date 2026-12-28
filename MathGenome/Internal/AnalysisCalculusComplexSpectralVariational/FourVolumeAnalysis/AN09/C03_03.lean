import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.RealSpectralFamily
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CalculusAgreement
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C01_05

open ExpandedFA.SpectralMeasure Set
namespace FourVolumeAnalysis.AN09
universe u

set_option maxHeartbeats 800000 in
theorem atomsGapsRealAxis : PVMSpec.atomsGapsRealAxis.{u} := by
  refine ⟨realSpectralFamily, ?_⟩
  intro H _ _ _ _ N hN E hE K₁ K₂ h₁ h₂ hd hK
  let B : Set (spectrum ℂ N) := {z | (z : ℂ) ∈ K₁}
  have hB : MeasurableSet B := h₁.isClosed.measurableSet.preimage measurable_subtype_coe
  obtain ⟨Φ, hi, hc, _⟩ := continuousNormalCalculus N hN
  obtain ⟨F, _, hu, _, _, hext, _⟩ := projectionValuedSpectralTheorem N hN
  have cutoff (U : Set ℂ) (f : ℂ → ℂ) (ho : IsOpen U) (hs : spectrum ℂ N ⊆ U)
      (hf : DifferentiableOn ℂ f U) (hf₁ : EqOn f (fun _ => 1) K₁)
      (hf₂ : EqOn f (fun _ => 0) K₂) : holomorphicValue N U f = E B := by
    let g : C(spectrum ℂ N, ℂ) := ⟨fun z => f z.val, (hf.continuousOn.mono hs).domRestrict⟩
    have hg : ⇑g = B.indicator (fun _ => (1 : ℂ)) := by
      funext z
      have hz : (z : ℂ) ∈ K₁ ∪ K₂ := hK.subset z.property
      rcases hz with hz | hz
      · rw [indicator_of_mem (show z ∈ B from hz)]
        exact hf₁ hz
      · have hn : z ∉ B := fun h => Set.disjoint_left.mp hd h hz
        rw [indicator_of_notMem hn]
        exact hf₂ hz
    calc
      holomorphicValue N U f = Φ g := ((calculusAgreement N hN Φ hi hc).2 U ho hs f hf).symm
      _ = F.spectralIntegral g := (hext Φ hi hc g).symm
      _ = F B := by rw [hg]; exact (boundedCalculus.2 F).2.1 B hB
      _ = E B := (hu E hE B hB).symm
  refine ⟨?_, cutoff⟩
  obtain ⟨P, splitP, _, ⟨V₁, V₂, o₁, o₂, d, s₁, s₂, hf, hp⟩, _⟩ :=
    rieszLocalization N K₁ K₂ h₁ h₂ hd hK
  have hs : spectrum ℂ N ⊆ V₁ ∪ V₂ := by
    rw [hK]
    exact union_subset_union s₁ s₂
  have eq : P = E B := hp.symm.trans (cutoff _ _ (o₁.union o₂) hs hf
    (fun _ hz => indicator_of_mem (s₁ hz) _)
    (fun _ hz => indicator_of_notMem (fun h => Set.disjoint_left.mp d h (s₂ hz)) _))
  rw [eq] at splitP
  exact splitP

end FourVolumeAnalysis.AN09
