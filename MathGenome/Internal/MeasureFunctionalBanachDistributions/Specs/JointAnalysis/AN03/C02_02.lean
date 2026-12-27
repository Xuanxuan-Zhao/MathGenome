import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_01

open Filter MeasureTheory
open scoped Topology ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.C02_02

def countable_sup : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {ι : Type v} [Countable ι] (f : ι → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => ⨆ i, f i x)

def countable_inf : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {ι : Type v} [Countable ι] (f : ι → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => ⨅ i, f i x)

def countable_limsup : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : ℕ → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => limsup (fun n => f n x) atTop)

def countable_liminf : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : ℕ → X → EReal),
    (∀ i, Measurable (f i)) → Measurable (fun x => liminf (fun n => f n x) atTop)

def nonnegative_approximation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ≥0∞), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ,
      (∀ n x, 0 ≤ s n x) ∧
      (∀ x, Monotone (fun n => s n x)) ∧
      (∀ n x, ENNReal.ofReal (s n x) ≤ f x) ∧
      ∀ x, Tendsto (fun n => ENNReal.ofReal (s n x)) atTop (𝓝 (f x))

def real_approximation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℝ), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ, ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))

def complex_approximation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → ℂ), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℂ, ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x))

def extended_real_approximation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (f : X → EReal), Measurable f →
    ∃ s : ℕ → SimpleFunc X ℝ, ∀ x, Tendsto (fun n => (s n x : EReal)) atTop (𝓝 (f x))

end Specs.JointAnalysis.AN03.C02_02
