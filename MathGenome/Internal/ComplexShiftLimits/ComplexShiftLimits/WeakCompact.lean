import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WeakCompact
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace ComplexShiftLimits

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

universe u

/-- A sequence of probability laws on a compact metrizable space has a weakly
convergent subsequence. -/
theorem probabilityMeasureSubsequence : Specs.probabilityMeasureSubsequence.{u} := by
  intro E _ _ _ _ _ μ
  exact CompactSpace.tendsto_subseq μ

/-- A sequence of uniformly mass-bounded finite measures on a compact metrizable
space has a weakly convergent subsequence with the same mass bound. -/
theorem finiteMeasureSubsequence : Specs.finiteMeasureSubsequence.{u} := by
  intro E _ _ _ _ _ C μ hμ
  rcases isEmpty_or_nonempty E with hE | hE
  · let := hE
    have heq (n : ℕ) : μ n = 0 :=
      FiniteMeasure.toMeasure_injective (Measure.eq_zero_of_isEmpty _)
    refine ⟨0, id, by simpa only [FiniteMeasure.zero_mass] using (zero_le : 0 ≤ C),
      strictMono_id, ?_⟩
    simpa only [Function.comp_def, heq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : FiniteMeasure E)) atTop (𝓝 0))
  · let := hE
    let massAndLaw (n : ℕ) : ℝ≥0 × ProbabilityMeasure E := ((μ n).mass, (μ n).normalize)
    have hcompact : IsCompact (Icc (0 : ℝ≥0) C ×ˢ (univ : Set (ProbabilityMeasure E))) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨⟨c, P⟩, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (x := massAndLaw)
      (fun n ↦ ⟨⟨zero_le, hμ n⟩, mem_univ _⟩)
    rw [nhds_prod_eq] at hlim
    have hm : Tendsto (fun n ↦ (μ (φ n)).mass) atTop (𝓝 c) := by
      simpa only [massAndLaw, Function.comp_def] using hlim.fst
    have hp : Tendsto (fun n ↦ (μ (φ n)).normalize.toFiniteMeasure) atTop
        (𝓝 P.toFiniteMeasure) := by
      simpa only [massAndLaw, Function.comp_def] using
        (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto P).comp hlim.snd
    have hweak : Tendsto (μ ∘ φ) atTop (𝓝 (c • P.toFiniteMeasure)) := by
      simpa only [Function.comp_def, ← FiniteMeasure.self_eq_mass_smul_normalize] using hm.smul hp
    exact ⟨c • P.toFiniteMeasure, φ, le_of_tendsto' hweak.mass (fun n ↦ hμ (φ n)),
      hφ, hweak⟩

end ComplexShiftLimits
