import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C02_01

open Filter MeasureTheory
open scoped Topology ENNReal
universe u v

namespace JointAnalysis.AN03.C02_02

theorem countable_sup :
  ∀ {X : Type u} [MeasurableSpace X] {ι : Type v} [Countable ι] (f : ι → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => ⨆ i, f i x) := by
  intro X m ι c f hf
  exact Measurable.iSup hf

theorem countable_inf :
  ∀ {X : Type u} [MeasurableSpace X] {ι : Type v} [Countable ι] (f : ι → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => ⨅ i, f i x) := by
  intro X m ι c f hf
  exact Measurable.iInf hf

theorem countable_limsup :
  ∀ {X : Type u} [MeasurableSpace X] (f : ℕ → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => limsup (fun n => f n x) atTop) := by
  intro X m f hf
  exact Measurable.limsup hf

theorem countable_liminf :
  ∀ {X : Type u} [MeasurableSpace X] (f : ℕ → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => liminf (fun n => f n x) atTop) := by
  intro X m f hf
  exact Measurable.liminf hf

theorem nonnegative_approximation :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ≥0∞), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ,
      (∀ n x, 0 ≤ s n x) ∧
      (∀ x, Monotone (fun n => s n x)) ∧
      (∀ n x, ENNReal.ofReal (s n x) ≤ f x) ∧
      ∀ x, Tendsto (fun n => ENNReal.ofReal (s n x)) atTop (𝓝 (f x)) := by
  intro X m f hf
  exact D11.Ch04.SimpleApproximation.nonnegative_approximation f hf

theorem real_approximation :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ, ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x)) := by
  intro X m f hf
  obtain ⟨s, _, _, hs⟩ := D11.Ch04.SimpleApproximation.real_approximation f hf
  exact ⟨s, hs⟩

theorem complex_approximation :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℂ), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℂ, ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x)) := by
  intro X m f hf
  exact D11.Ch04.SimpleApproximation.complex_approximation f hf

theorem extended_real_approximation :
  ∀ {X : Type u} [MeasurableSpace X] (f : X → EReal), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ, ∀ x, Tendsto (fun n => (s n x : EReal)) atTop (𝓝 (f x)) := by
  intro X m f hf
  obtain ⟨s, _, _, hs⟩ := D11.Ch04.SimpleApproximation.extended_real_approximation f hf
  exact ⟨s, hs⟩

end JointAnalysis.AN03.C02_02
