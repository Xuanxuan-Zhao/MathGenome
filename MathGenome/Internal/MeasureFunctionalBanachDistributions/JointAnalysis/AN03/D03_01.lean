import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Tightness
import MathGenome.Internal.RealAnalysis.D11.Ch18.PolishTightnessRegular

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace JointAnalysis.AN03.D03_01

universe u

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SeparableSpace S]
  [m : MeasurableSpace S] [BorelSpace S] (μ : FiniteMeasure S)

theorem regular (E : Set S) (hE : MeasurableSet E) (ε : ℝ) (hε : 0 < ε) :
    ∃ K U : Set S, IsCompact K ∧ IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
      (μ : Measure S) (E \ K) < ENNReal.ofReal ε ∧
      (μ : Measure S) (U \ E) < ENNReal.ofReal ε := by
  have hm : m = borel S := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace S := borel S
  exact D11.Ch18.PolishTightnessRegular.polish_tightness_regular
    (μ : Measure S) (measure_lt_top _ _) E hE ε hε

theorem tight : Tightness.Tight μ := by
  intro ε hε
  -- A smaller finite tolerance also handles ε = ∞.
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hfin := (hδε.trans_le le_top).ne
  obtain ⟨K, _, hK, _, _, _, hmass, _⟩ :=
    regular μ Set.univ MeasurableSet.univ δ.toReal (ENNReal.toReal_pos hδ.ne' hfin)
  rw [ENNReal.ofReal_toReal hfin] at hmass
  exact ⟨K, hK, by simpa [Set.sdiff_eq] using hmass.trans hδε⟩

end JointAnalysis.AN03.D03_01
