import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C03_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.ChartTests

open Filter Topology
open D04.RegularLevel.LevelGraph
open Specs.D04.C04.RegularLevel.Model

namespace FourVolumeAnalysis.AN02

theorem regular_level_second_variation :
    Specs.FourVolumeAnalysis.AN02.regular_level_second_variation := by
  intro n q U f G a c ℓ hU hf hG ha hc hs hℓ
  obtain ⟨_, d, hd, geom⟩ := regular_level_local 2 U G c a
    (by constructor <;> norm_num) hU hG ⟨ha, hc⟩ hs
  obtain ⟨hu, he⟩ := inverse_mem d a ⟨⟨ha, hc⟩, hd⟩
  obtain ⟨ho, _, _, _, ht, _, htan⟩ := geom
  obtain ⟨hi, hr, _⟩ := htan _ hu
  rw [he] at hr
  -- Projection is continuous and is a right inverse on the local level.
  have hcov : 𝓝[level U G c] a ≤ map d.θ (𝓝 (d.projection a)) := by
    intro s h
    have hp : d.projection ⁻¹' (d.θ ⁻¹' s) ∈ 𝓝 a :=
      d.projection.continuous.continuousAt (mem_map.mp h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp,
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hd), self_mem_nhdsWithin] with x hx hx' hxM
    change d.θ (d.projection x) ∈ s at hx
    rwa [(inverse_mem d x ⟨hxM, hx'⟩).2] at hx
  exact (chart_tests d.open_A hU ht hf hG (fun {u} h => (theta_mem d u h).1.1)
    hu he (fun u h => (theta_mem d u h).1.2) hℓ hcov hi (by rw [← hr]; rfl)).2

end FourVolumeAnalysis.AN02
