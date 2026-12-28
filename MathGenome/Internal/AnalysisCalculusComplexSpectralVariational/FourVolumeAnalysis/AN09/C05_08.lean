import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.UnboundedSpectralCommutation

open ExpandedFA.Unbounded
open ExpandedFA.Unbounded.UnboundedSpectralCommutation
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace FourVolumeAnalysis.AN09
universe u

theorem spectralCommutation : CommutationSpec.statement.{u} := by
  intro H _ _ _ N h S
  let E := normalSpectralMeasure N h
  have coord : pvmIntegral E id = N := (normalSpectralRepresentation N h).1
  obtain ⟨⟨C⟩, hC⟩ := realizationLaws E
  have bridge := (hC C).2.2
  have repr : measurableIntegral C id = N := (bridge id measurable_id).trans coord
  have invariant (hp : ∀ A : Set ℂ, MeasurableSet A → Commute S (E A))
      (f : ℂ → ℂ) (hf : Measurable f) :
      ∀ x y, (x, y) ∈ (pvmIntegral E f).graph →
        (S x, S y) ∈ (pvmIntegral E f).graph := by
    have hg := measurable_graph_commutes C S hp f hf
    rw [bridge f hf] at hg
    exact hg
  refine ⟨⟨fun hp => ?_, fun hi => ?_⟩, ?_⟩
  · have hg := invariant hp id measurable_id
    rw [coord] at hg
    have ha : pvmIntegral E (star id) = N.adjoint := by
      rw [← coord]
      exact (truncationLaws E id measurable_id).2.2.2.1.symm
    have hs := invariant hp (star id) (continuous_star : Continuous (star : ℂ → ℂ)).measurable
    rw [ha] at hs
    exact ⟨(product_le_iff_graph N S).mpr hg, (product_le_iff_graph N.adjoint S).mpr hs⟩
  · exact (spectral_commutation H N h.2.1 h.1 h.2.2 S hi.1 hi.2 E C repr).1
  · intro hp f hf T x
    have hg := invariant hp f hf _ _ (T.mem_graph x)
    have hx := LinearPMap.mem_domain_of_mem_graph hg
    exact ⟨hx, T.mem_graph_snd_inj hg (T.mem_graph ⟨S x, hx⟩) rfl⟩

end FourVolumeAnalysis.AN09
