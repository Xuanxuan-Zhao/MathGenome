import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Egorov

open MeasureTheory Filter
open scoped Topology
universe u

namespace JointAnalysis.AN03.C02_07

theorem egorovReal :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (g : X → ℝ),
    (∀ n, Measurable (f n)) → Measurable g →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ ε : ℝ, 0 < ε → ∃ N : Set X, MeasurableSet N ∧ μ N < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop Nᶜ := by
  intro X m μ hμ f g hf hg hfg ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨N, hN, hbound, hconv⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n => (hf n).stronglyMeasurable) hg.stronglyMeasurable hfg hδ
  exact ⟨N, hN, hbound.trans_lt hδε, hconv⟩

theorem egorovComplex :
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℂ) (g : X → ℂ),
    (∀ n, Measurable (f n)) → Measurable g →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ ε : ℝ, 0 < ε → ∃ N : Set X, MeasurableSet N ∧ μ N < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop Nᶜ := by
  intro X m μ hμ f g hf hg hfg ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨N, hN, hbound, hconv⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun n => (hf n).stronglyMeasurable) hg.stronglyMeasurable hfg hδ
  exact ⟨N, hN, hbound.trans_lt hδε, hconv⟩

end JointAnalysis.AN03.C02_07
