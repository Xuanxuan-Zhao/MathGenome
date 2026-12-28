import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_02
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.MeromorphicGreatPicard

open D12Complex Set
open scoped Topology

namespace FourVolumeAnalysis.AN04.D03_02

private theorem infinite_on_neighborhoods {α : Type} {f : ℂ → α} {a : ℂ} {v : α}
    (h : ∀ r : ℝ, 0 < r → {z | z ∈ puncturedDisk a r ∧ f z = v}.Infinite) :
    ∀ U ∈ 𝓝[≠] a, {z | z ∈ U ∧ z ≠ a ∧ f z = v}.Infinite := by
  intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  apply (h r hr).mono
  rintro z ⟨⟨hpos, hlt⟩, hz⟩
  have hne : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  exact ⟨hsub ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hne⟩, hne, hz⟩

theorem holomorphic : Specs.FourVolumeAnalysis.AN04.D03_02.holomorphic := by
  intro f a he
  obtain ⟨hc, h⟩ := MeromorphicGreatPicard.holomorphic_great_picard f a he
  exact ⟨hc, fun v hv => infinite_on_neighborhoods (h v hv)⟩

theorem sphere : Specs.FourVolumeAnalysis.AN04.D03_02.sphere := by
  intro f a R hR hf he
  obtain ⟨hc, h⟩ := MeromorphicGreatPicard.sphere_great_picard a R f hR hf he
  exact ⟨hc, fun v hv => infinite_on_neighborhoods (h v hv)⟩

theorem meromorphic : Specs.FourVolumeAnalysis.AN04.D03_02.meromorphic := by
  intro f a R hR hf he
  obtain ⟨hc, h⟩ := MeromorphicGreatPicard.meromorphic_great_picard a R f hR hf he
  exact ⟨hc, fun v hv => infinite_on_neighborhoods (h v hv)⟩

end FourVolumeAnalysis.AN04.D03_02
