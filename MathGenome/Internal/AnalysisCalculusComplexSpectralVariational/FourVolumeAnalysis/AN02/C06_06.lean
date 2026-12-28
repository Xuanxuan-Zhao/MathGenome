import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.RankFiber
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.RankMultiplier
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.ChartTests

open Set Filter Topology
open Specs.D04.C01.EuclideanInterfaces.Model

namespace FourVolumeAnalysis.AN02

theorem constantRankSecondVariation :
    Specs.FourVolumeAnalysis.AN02.constantRankSecondVariation := by
  intro n m U f G a c k hU hf hG ha hc hk M T B
  have fiber := rankFiber U G a c k hU hG ha hc hk
  refine ⟨fiber, rankMultiplier U f G a c k hU hf hG ha hc hk, ?_⟩
  intro ℓ hℓ
  obtain ⟨_, Φ, J, V, θ, π, haΦ, hsub, _, _, _, _, _, _, _, ho, hz, _, hθ0, hθ,
    hπ, hm, _, hi, hinj, hr, _, _⟩ := fiber
  -- Pull parameter neighborhoods back along the inverse on the local fiber.
  have hcov : 𝓝[M] a ≤ Filter.map θ (𝓝 0) := by
    have hs := Φ.open_source.mem_nhds haΦ
    have hπ0 : π a = 0 := by
      rw [← hθ0]
      exact hi.2 hz
    have ht : Tendsto π (𝓝[M] a) (𝓝 0) := by
      rw [← hπ0]
      exact (hπ.contDiffAt hs).continuousAt.continuousWithinAt
    intro s h
    have hp : ∀ᶠ x in 𝓝[M] a, θ (π x) ∈ s := ht (mem_map.mp h)
    filter_upwards [hp, mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with x hx hxΦ hxM
    rwa [hi.1 (show x ∈ Φ.source ∩ G ⁻¹' {c} from ⟨hxΦ, hxM.2⟩)] at hx
  have hrange : Set.range (fderiv ℝ θ 0) = (T : Set (E n)) :=
    congrArg (fun S : Submodule ℝ (E n) => (S : Set (E n))) hr
  obtain ⟨hind, tests⟩ := chart_tests ho hU hθ hf hG (fun _ h => hsub (hm h).1)
    hz hθ0 (fun _ h => (hm h).2) hℓ hcov hinj hrange
  exact ⟨fun l hl => ⟨multiplier_eqOn_range f G a ℓ l hℓ hl, hind l hl⟩, tests⟩

end FourVolumeAnalysis.AN02
