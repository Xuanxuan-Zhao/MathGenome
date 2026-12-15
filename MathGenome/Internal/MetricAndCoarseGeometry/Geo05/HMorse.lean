import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMorseLocalization
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMorseUniform
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMorseReverse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMorse

open Set unitInterval

namespace Geo05

universe u

/-- Morse stability of quasigeodesic segments in a uniformly slim geodesic space. -/
theorem morse_stability : HMorseSpec.morse_stability.{u} := by
  intro δ lam ε hδ hlam hε
  obtain ⟨D₀, hD₀, huniform⟩ := morseUniform δ lam ε hδ hlam hε
  let M := lam ^ 2 * (2 * (D₀ + 1) + ε) + ε + D₀ + 1
  have hmargin : D₀ + 1 ≤ M := by
    have hnonneg : 0 ≤ lam ^ 2 * (2 * (D₀ + 1) + ε) + ε := by positivity
    dsimp [M]
    linarith only [hnonneg]
  refine ⟨M, (by positivity : 0 ≤ D₀ + 1).trans hmargin, ?_⟩
  intro X _ hgeo hslim a b hab q hq γ
  obtain ⟨D, hmax, hlocal⟩ := morseLocalization hgeo hslim hab q hq γ
  have hD : 0 ≤ D := Metric.infDist_nonneg.trans (hmax.2 (mem_range_self (0 : I)))
  have hbound : D ≤ D₀ := by
    apply huniform D hD
    rcases le_or_gt D (2 * δ + 1) with hsmall | hlarge
    · exact Or.inl hsmall
    · exact Or.inr (hlocal hlarge)
  have hnear (s : I) : Metric.infDist (γ.val s) (range q) ≤ D₀ :=
    (hmax.2 (mem_range_self s)).trans hbound
  have hnonempty : (range q).Nonempty := ⟨_, mem_range_self ⟨a, le_rfl, hab⟩⟩
  apply Metric.hausdorffEDist_le_of_mem_edist
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := morse_reverse hab q γ hq hD₀ hnear t
    exact ⟨γ.val s, mem_range_self s, by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hs⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨y, hy, hsy⟩ := (Metric.infDist_lt_iff hnonempty).mp
      ((hnear s).trans_lt (lt_add_one D₀))
    exact ⟨y, hy, by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hsy.le.trans hmargin)⟩

end Geo05
